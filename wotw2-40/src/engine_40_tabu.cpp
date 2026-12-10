#include "oracle_40.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <thread>
#include <tuple>
#include <unistd.h>
#include <utility>
#include <vector>

namespace {

struct GraphState {
    int n = 0;
    std::array<std::uint64_t, 64> adj{};
    int p = 0;
    int b = 0;
    int f = 0;
    int score = 0;
};

struct ParetoEntry {
    int n = 0;
    int p = 0;
    int b = 0;
    int f = 0;
    int score = 0;
    int m = 0;
    std::vector<std::pair<int, int>> edges;
};

struct Config {
    int n_min = 14;
    int n_max = 32;
    int threads = 8;
    int steps = 2500;
    int restarts = 3;
    int tabu_tenure = 12;
    std::uint64_t seed = 40ULL;
    double time_limit_sec = 0.0;
    std::string out_path = "results/pareto_wow40.json";
    std::string verifier_path = "verifier/verify_40.py";
    std::string python_bin = "python3";
};

std::vector<std::pair<int, int>> extract_edges(const std::array<std::uint64_t, 64>& adj, int n) {
    std::vector<std::pair<int, int>> edges;
    for (int u = 0; u < n; ++u) {
        std::uint64_t nbrs = adj[static_cast<std::size_t>(u)] >> (u + 1);
        int v = u + 1;
        while (nbrs != 0ULL) {
            int tz = std::countr_zero(nbrs);
            v += tz;
            edges.emplace_back(u, v);
            nbrs >>= (tz + 1);
            ++v;
        }
    }
    return edges;
}

inline void add_edge(std::array<std::uint64_t, 64>& adj, int u, int v) {
    adj[static_cast<std::size_t>(u)] |= (1ULL << v);
    adj[static_cast<std::size_t>(v)] |= (1ULL << u);
}

inline void toggle_edge(std::array<std::uint64_t, 64>& adj, int u, int v) {
    adj[static_cast<std::size_t>(u)] ^= (1ULL << v);
    adj[static_cast<std::size_t>(v)] ^= (1ULL << u);
}

inline bool has_edge(const std::array<std::uint64_t, 64>& adj, int u, int v) {
    return ((adj[static_cast<std::size_t>(u)] >> v) & 1ULL) != 0ULL;
}

// Build diverse connected non-traceable seeds (p(G) >= 2) with C4-dense bipartite cores.
std::array<std::uint64_t, 64> make_seed_graph(int n, int mode, std::mt19937_64& rng) {
    std::array<std::uint64_t, 64> adj{};
    if (n < 4) return adj;

    if (mode % 4 == 0) {
        // Unbalanced complete bipartite K_{a, n-a} with optional sparse chords inside A
        // Keeping B = {a..n-1} independent ensures p(G) >= (n - a) - a = n - 2a >= 2.
        int max_a = std::max(2, (n - 2) / 2);
        int a = std::uniform_int_distribution<int>(1, std::min(max_a, std::max(2, n / 3)))(rng);
        for (int u = 0; u < a; ++u) {
            for (int v = a; v < n; ++v) {
                add_edge(adj, u, v);
            }
        }
        // Optional chords inside A (still p >= (n-a)-a >= 2)
        if (a >= 2 && (rng() % 2ULL == 0ULL)) {
            for (int u = 0; u < a; ++u) {
                for (int v = u + 1; v < a; ++v) {
                    if (rng() % 3ULL == 0ULL) add_edge(adj, u, v);
                }
            }
        }
        // Randomly drop a few edges between A and B while maintaining connectivity
        int drops = std::uniform_int_distribution<int>(0, a)(rng);
        for (int d = 0; d < drops; ++d) {
            int u = static_cast<int>(rng() % static_cast<std::uint64_t>(a));
            int v = a + static_cast<int>(rng() % static_cast<std::uint64_t>(n - a));
            if (has_edge(adj, u, v)) {
                toggle_edge(adj, u, v);
                if (!wow40::is_connected(adj.data(), n)) {
                    toggle_edge(adj, u, v);
                }
            }
        }
    } else if (mode % 4 == 1) {
        // Small vertex cut S of size C separating V\S into C+P dense bipartite clusters
        int C = std::uniform_int_distribution<int>(1, std::min(3, std::max(1, (n - 3) / 3)))(rng);
        int P = std::uniform_int_distribution<int>(2, std::min(4, n - 2 * C))(rng);
        int K = C + P;
        int rem = n - C;
        std::vector<int> sizes(static_cast<std::size_t>(K), 1);
        for (int i = 0; i < rem - K; ++i) {
            sizes[rng() % static_cast<std::size_t>(K)] += 1;
        }
        int cur = C;
        for (int k = 0; k < K; ++k) {
            int sz = sizes[static_cast<std::size_t>(k)];
            int start = cur;
            int end = cur + sz;
            cur = end;
            // Make component bipartite-dense inside [start, end)
            if (sz >= 2) {
                int half = std::max(1, sz / 2);
                for (int u = start; u < start + half; ++u) {
                    for (int v = start + half; v < end; ++v) {
                        add_edge(adj, u, v);
                    }
                }
            }
            // Connect to cut S
            for (int s = 0; s < C; ++s) {
                int target = start + static_cast<int>(rng() % static_cast<std::uint64_t>(sz));
                add_edge(adj, s, target);
                if (sz >= 2 && (rng() % 2ULL == 0ULL)) {
                    int target2 = start + static_cast<int>(rng() % static_cast<std::uint64_t>(sz));
                    if (target2 != target) add_edge(adj, s, target2);
                }
            }
        }
        // Connect S vertices densely
        for (int u = 0; u < C; ++u) {
            for (int v = u + 1; v < C; ++v) {
                if (rng() % 2ULL == 0ULL) add_edge(adj, u, v);
            }
        }
    } else if (mode % 4 == 2) {
        // Blow-up of K_{2,4} / K_{3,3}-hybrid: two dense bipartite blocks + extra independent layer
        int a = std::max(2, n / 4);
        int b = std::max(a + 2, n - a);
        if (a + b > n) {
            a = std::max(2, (n - 2) / 3);
            b = n - a;
        }
        for (int u = 0; u < a; ++u) {
            for (int v = a; v < n; ++v) {
                if (rng() % 10ULL < 8ULL) add_edge(adj, u, v);
            }
        }
        // Ensure connectivity
        for (int v = 1; v < n; ++v) {
            if (adj[static_cast<std::size_t>(v)] == 0ULL) {
                int u = static_cast<int>(rng() % static_cast<std::uint64_t>(a));
                add_edge(adj, u, v);
            }
        }
        if (!wow40::is_connected(adj.data(), n)) {
            for (int v = 1; v < n; ++v) {
                add_edge(adj, 0, v);
            }
        }
    } else {
        // Star-seeded sparse-hub graph guaranteed non-traceable
        int hubs = std::max(1, std::min(3, (n - 3) / 3));
        for (int u = 0; u < hubs; ++u) {
            for (int v = u + 1; v < hubs; ++v) add_edge(adj, u, v);
        }
        for (int v = hubs; v < n; ++v) {
            int h = static_cast<int>(rng() % static_cast<std::uint64_t>(hubs));
            add_edge(adj, h, v);
            if (hubs >= 2 && (rng() % 3ULL == 0ULL)) {
                int h2 = static_cast<int>(rng() % static_cast<std::uint64_t>(hubs));
                if (h2 != h) add_edge(adj, h2, v);
            }
        }
    }

    // Fallback: if accidentally traceable (p == 1), switch to clean K_{2, n-2}
    bool non_traceable = wow40::is_connected(adj.data(), n);
    if (non_traceable) {
        if (n <= 20) {
            non_traceable = !wow40::check_path_cover_at_most(adj.data(), n, 1, nullptr);
        } else {
            int p_tmp = 0, b_tmp = 0, f_tmp = 0;
            non_traceable = wow40::eval_invariants_bounded(adj.data(), n, 15000ULL, &p_tmp, &b_tmp, &f_tmp) && (p_tmp >= 2);
        }
    }
    if (!non_traceable) {
        adj.fill(0ULL);
        int a = std::max(1, std::min(3, (n - 2) / 2));
        for (int u = 0; u < a; ++u) {
            for (int v = a; v < n; ++v) add_edge(adj, u, v);
        }
    }
    return adj;
}

bool eval_if_non_traceable(const std::array<std::uint64_t, 64>& adj, int n,
                           int& p_out, int& b_out, int& f_out, int& score_out) {
    if (!wow40::is_connected(adj.data(), n)) return false;
    if (n <= 20) {
        if (wow40::check_path_cover_at_most(adj.data(), n, 1, nullptr)) return false;
        p_out = wow40::exact_path_cover(adj.data(), n, nullptr);
        if (p_out < 2) return false;
        b_out = wow40::exact_max_bipartite(adj.data(), n);
        f_out = wow40::exact_max_forest(adj.data(), n, nullptr);
    } else {
        // Use bounded exact solver for n in [21, 32] so dense edge toggles never stall
        if (!wow40::eval_invariants_bounded(adj.data(), n, 25000ULL, &p_out, &b_out, &f_out)) {
            return false;
        }
        if (p_out < 2) return false;
    }
    score_out = 2 * f_out - (p_out + b_out);
    return true;
}

bool parse_int_strict(const std::string& s, int& out) {
    if (s.empty()) return false;
    const char* begin = s.data();
    const char* end = begin + s.size();
    auto [ptr, ec] = std::from_chars(begin, end, out);
    return ec == std::errc{} && ptr == end;
}

bool parse_u64_strict(const std::string& s, std::uint64_t& out) {
    if (s.empty()) return false;
    const char* begin = s.data();
    const char* end = begin + s.size();
    auto [ptr, ec] = std::from_chars(begin, end, out);
    return ec == std::errc{} && ptr == end;
}

bool parse_double_strict(const std::string& s, double& out) {
    if (s.empty()) return false;
    char* end = nullptr;
    errno = 0;
    double val = std::strtod(s.c_str(), &end);
    if (errno != 0 || end != s.c_str() + s.size() || !std::isfinite(val)) {
        return false;
    }
    out = val;
    return true;
}

bool write_all_fd(int fd, const std::string& data) {
    std::size_t off = 0;
    while (off < data.size()) {
        ssize_t n = ::write(fd, data.data() + off, data.size() - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        off += static_cast<std::size_t>(n);
    }
    return true;
}

bool run_verifier_exec(const std::string& python_bin, const std::string& verifier_path,
                       const std::string& json_path) {
    std::string py = python_bin;
    std::string vp = verifier_path;
    std::string flag_json = "--json";
    std::string jp = json_path;
    std::string flag_slack = "--slack";
    std::string zero = "0";

    pid_t pid = ::fork();
    if (pid < 0) return false;
    if (pid == 0) {
        std::array<char*, 7> argv = {
            py.data(),
            vp.data(),
            flag_json.data(),
            jp.data(),
            flag_slack.data(),
            zero.data(),
            nullptr,
        };
        ::execvp(py.c_str(), argv.data());
        ::_exit(127);
    }
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) return false;
    }
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

void write_counterexample_if_verified(const Config& cfg, int n, int p, int b, int f,
                                      const std::vector<std::pair<int, int>>& edges) {
    std::error_code ec;
    std::filesystem::create_directories("results", ec);
    std::string tmp_in_tmpl = "results/.tabu_candidate_" + std::to_string(n) + "_XXXXXX";
    std::vector<char> tmpl_buf(tmp_in_tmpl.begin(), tmp_in_tmpl.end());
    tmpl_buf.push_back('\0');
    int cand_fd = ::mkstemp(tmpl_buf.data());
    if (cand_fd < 0) return;
    std::string tmp_in(tmpl_buf.data());

    std::ostringstream cand_os;
    cand_os << "{\"n\":" << n << ",\"edges\":[";
    for (std::size_t i = 0; i < edges.size(); ++i) {
        if (i > 0) cand_os << ",";
        cand_os << "[" << edges[i].first << "," << edges[i].second << "]";
    }
    cand_os << "]}\n";
    bool wrote_cand = write_all_fd(cand_fd, cand_os.str());
    ::close(cand_fd);

    if (wrote_cand && run_verifier_exec(cfg.python_bin, cfg.verifier_path, tmp_in)) {
        std::string ce_tmpl = "results/.COUNTEREXAMPLE_FOUND_XXXXXX";
        std::vector<char> ce_buf(ce_tmpl.begin(), ce_tmpl.end());
        ce_buf.push_back('\0');
        int ce_fd = ::mkstemp(ce_buf.data());
        if (ce_fd >= 0) {
            std::string tmp_ce(ce_buf.data());
            std::ostringstream ce_os;
            ce_os << "{\n"
                  << "  \"source\": \"engine_40_tabu\",\n"
                  << "  \"n\": " << n << ",\n"
                  << "  \"p\": " << p << ",\n"
                  << "  \"b\": " << b << ",\n"
                  << "  \"f\": " << f << ",\n"
                  << "  \"slack\": " << (2 * f - (p + b)) << ",\n"
                  << "  \"edges\": [";
            for (std::size_t i = 0; i < edges.size(); ++i) {
                if (i > 0) ce_os << ", ";
                ce_os << "[" << edges[i].first << ", " << edges[i].second << "]";
            }
            ce_os << "]\n}\n";
            bool ok = write_all_fd(ce_fd, ce_os.str());
            ::fsync(ce_fd);
            ::close(ce_fd);
            if (ok) {
                std::filesystem::rename(tmp_ce, "results/COUNTEREXAMPLE_FOUND.json", ec);
                if (!ec) {
                    std::cout << "[CONFIRMED COUNTEREXAMPLE] n=" << n
                              << " p=" << p << " b=" << b << " f=" << f
                              << " saved=results/COUNTEREXAMPLE_FOUND.json" << std::endl;
                } else {
                    std::filesystem::remove(tmp_ce, ec);
                }
            } else {
                std::filesystem::remove(tmp_ce, ec);
            }
        }
    }
    std::filesystem::remove(tmp_in, ec);
}

}  // namespace

int main(int argc, char** argv) {
    Config cfg;
    unsigned hw = std::thread::hardware_concurrency();
    if (hw > 0) cfg.threads = static_cast<int>(hw);

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const std::string& flag) -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << flag << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        auto need_int = [&](const std::string& flag) -> int {
            int val = 0;
            if (!parse_int_strict(need_val(flag), val)) {
                std::cerr << "Invalid integer for " << flag << "\n";
                std::exit(2);
            }
            return val;
        };
        if (arg == "--n") {
            int val = need_int(arg);
            cfg.n_min = val;
            cfg.n_max = val;
        } else if (arg == "--n-min") {
            cfg.n_min = need_int(arg);
        } else if (arg == "--n-max") {
            cfg.n_max = need_int(arg);
        } else if (arg == "--threads") {
            cfg.threads = std::max(1, need_int(arg));
        } else if (arg == "--steps") {
            cfg.steps = std::max(1, need_int(arg));
        } else if (arg == "--restarts") {
            cfg.restarts = std::max(1, need_int(arg));
        } else if (arg == "--tabu-tenure") {
            cfg.tabu_tenure = std::max(1, need_int(arg));
        } else if (arg == "--seed") {
            if (!parse_u64_strict(need_val(arg), cfg.seed)) {
                std::cerr << "Invalid unsigned integer for --seed\n";
                return 2;
            }
        } else if (arg == "--time-limit") {
            if (!parse_double_strict(need_val(arg), cfg.time_limit_sec) || cfg.time_limit_sec < 0.0) {
                std::cerr << "Invalid non-negative number for --time-limit\n";
                return 2;
            }
        } else if (arg == "--out") {
            cfg.out_path = need_val(arg);
        } else if (arg == "--verifier") {
            cfg.verifier_path = need_val(arg);
        } else if (arg == "--python") {
            cfg.python_bin = need_val(arg);
        } else if (arg == "--help" || arg == "-h") {
            std::cout << "Usage: engine_40_tabu [--n N | --n-min A --n-max B] "
                         "[--threads T] [--steps S] [--restarts R] [--time-limit SEC] "
                         "[--out PATH]\n";
            return 0;
        } else {
            std::cerr << "Unknown option: " << arg << "\n";
            return 2;
        }
    }

    if (cfg.n_min < 4 || cfg.n_max > 64 || cfg.n_min > cfg.n_max) {
        std::cerr << "Invalid n range: [" << cfg.n_min << ", " << cfg.n_max << "]\n";
        return 2;
    }

    auto t_start = std::chrono::steady_clock::now();

    std::mutex mtx;
    std::map<std::tuple<int, int, int>, ParetoEntry> pareto;
    std::map<int, int> min_score_per_n;
    std::atomic<bool> found_ce{false};
    std::atomic<std::uint64_t> total_evals{0};

    // Build work queue round-robin over n so every n in [n_min, n_max] runs immediately
    std::vector<std::pair<int, int>> work_items;
    for (int r = 0; r < cfg.restarts; ++r) {
        for (int n = cfg.n_min; n <= cfg.n_max; ++n) {
            work_items.emplace_back(n, r);
        }
    }
    std::atomic<std::size_t> next_idx{0};

    auto record_state = [&](int n, int p, int b, int f, int score,
                            const std::array<std::uint64_t, 64>& adj) {
        std::lock_guard<std::mutex> lock(mtx);
        auto it_n = min_score_per_n.find(n);
        if (it_n == min_score_per_n.end() || score < it_n->second) {
            min_score_per_n[n] = score;
        }
        auto key = std::make_tuple(n, p, b);
        auto it = pareto.find(key);
        if (it == pareto.end() || score < it->second.score) {
            auto edges = extract_edges(adj, n);
            pareto[key] = ParetoEntry{n, p, b, f, score, static_cast<int>(edges.size()), edges};
            if (score <= 0) {
                found_ce.store(true);
                write_counterexample_if_verified(cfg, n, p, b, f, edges);
            }
        }
    };

    auto worker_fn = [&](int tid) {
        std::mt19937_64 rng(cfg.seed + static_cast<std::uint64_t>(tid) * 0x9e3779b97f4a7c15ULL);
        while (!found_ce.load()) {
            if (cfg.time_limit_sec > 0.0) {
                double elapsed = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t_start).count();
                if (elapsed >= cfg.time_limit_sec) break;
            }
            std::size_t idx = next_idx.fetch_add(1);
            if (idx >= work_items.size()) break;

            int n = work_items[idx].first;
            int restart_id = work_items[idx].second;

            GraphState cur;
            cur.n = n;
            cur.adj = make_seed_graph(n, restart_id + tid, rng);
            if (!eval_if_non_traceable(cur.adj, n, cur.p, cur.b, cur.f, cur.score)) {
                continue;
            }
            total_evals.fetch_add(1);
            record_state(n, cur.p, cur.b, cur.f, cur.score, cur.adj);

            int best_local_score = cur.score;
            std::array<std::array<int, 64>, 64> tabu_until{};
            const int sample_moves = (n <= 20) ? 32 : 16;

            for (int step = 1; step <= cfg.steps && !found_ce.load(); ++step) {
                if (cfg.time_limit_sec > 0.0 && (step & 15) == 0) {
                    double elapsed = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t_start).count();
                    if (elapsed >= cfg.time_limit_sec) break;
                }

                // Collect current edges and non-edges for 2-edge swaps
                std::vector<std::pair<int, int>> cur_edges;
                std::vector<std::pair<int, int>> non_edges;
                cur_edges.reserve(static_cast<std::size_t>(n * (n - 1) / 2));
                non_edges.reserve(static_cast<std::size_t>(n * (n - 1) / 2));
                for (int u = 0; u < n; ++u) {
                    for (int v = u + 1; v < n; ++v) {
                        if (has_edge(cur.adj, u, v)) cur_edges.emplace_back(u, v);
                        else non_edges.emplace_back(u, v);
                    }
                }

                bool has_cand = false;
                GraphState best_cand;
                best_cand.score = 1000000;
                int move_u1 = -1, move_v1 = -1, move_u2 = -1, move_v2 = -1;

                for (int m_i = 0; m_i < sample_moves; ++m_i) {
                    bool do_swap = (!cur_edges.empty() && !non_edges.empty() && (rng() % 3ULL == 0ULL));
                    std::array<std::uint64_t, 64> nxt = cur.adj;
                    int u1 = -1, v1 = -1, u2 = -1, v2 = -1;
                    bool is_tabu = false;

                    if (do_swap) {
                        auto e1 = cur_edges[rng() % cur_edges.size()];
                        auto e2 = non_edges[rng() % non_edges.size()];
                        u1 = e1.first; v1 = e1.second;
                        u2 = e2.first; v2 = e2.second;
                        toggle_edge(nxt, u1, v1);
                        toggle_edge(nxt, u2, v2);
                        is_tabu = (tabu_until[static_cast<std::size_t>(u1)][static_cast<std::size_t>(v1)] > step) ||
                                  (tabu_until[static_cast<std::size_t>(u2)][static_cast<std::size_t>(v2)] > step);
                    } else {
                        int a = static_cast<int>(rng() % static_cast<std::uint64_t>(n));
                        int b = static_cast<int>(rng() % static_cast<std::uint64_t>(n));
                        if (a == b) continue;
                        if (a > b) std::swap(a, b);
                        u1 = a; v1 = b;
                        toggle_edge(nxt, u1, v1);
                        is_tabu = (tabu_until[static_cast<std::size_t>(u1)][static_cast<std::size_t>(v1)] > step);
                    }

                    int np = 0, nb = 0, nf = 0, nscore = 0;
                    if (!eval_if_non_traceable(nxt, n, np, nb, nf, nscore)) continue;
                    total_evals.fetch_add(1);

                    // Tabu aspiration: accept tabu move if it improves best_local_score or reaches <= 1
                    if (is_tabu && nscore >= best_local_score && nscore > 1) continue;

                    record_state(n, np, nb, nf, nscore, nxt);

                    if (!has_cand || nscore < best_cand.score) {
                        has_cand = true;
                        best_cand.n = n;
                        best_cand.adj = nxt;
                        best_cand.p = np;
                        best_cand.b = nb;
                        best_cand.f = nf;
                        best_cand.score = nscore;
                        move_u1 = u1; move_v1 = v1;
                        move_u2 = u2; move_v2 = v2;
                    }
                }

                if (!has_cand) continue;

                double progress = static_cast<double>(step) / static_cast<double>(cfg.steps);
                double temp = 1.2 * (1.0 - 0.85 * progress);
                int delta = best_cand.score - cur.score;
                bool accept = (delta <= 0);
                if (!accept) {
                    double prob = std::exp(-static_cast<double>(delta) / std::max(0.05, temp));
                    std::uniform_real_distribution<double> u01(0.0, 1.0);
                    accept = (u01(rng) < prob);
                }
                if (accept) {
                    cur = best_cand;
                    if (cur.score < best_local_score) best_local_score = cur.score;
                    if (move_u1 >= 0) {
                        tabu_until[static_cast<std::size_t>(move_u1)][static_cast<std::size_t>(move_v1)] =
                            step + cfg.tabu_tenure;
                    }
                    if (move_u2 >= 0) {
                        tabu_until[static_cast<std::size_t>(move_u2)][static_cast<std::size_t>(move_v2)] =
                            step + cfg.tabu_tenure;
                    }
                }
            }
        }
    };

    std::vector<std::thread> pool;
    int actual_threads = std::min<int>(cfg.threads, static_cast<int>(work_items.size()));
    if (actual_threads < 1) actual_threads = 1;
    pool.reserve(static_cast<std::size_t>(actual_threads));
    for (int t = 0; t < actual_threads; ++t) {
        pool.emplace_back(worker_fn, t);
    }
    for (auto& th : pool) th.join();

    double wall_sec = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t_start).count();

    // Atomically write Pareto JSON
    std::filesystem::path out_p(cfg.out_path);
    if (out_p.has_parent_path()) {
        std::filesystem::create_directories(out_p.parent_path());
    }
    std::string tmp_out = cfg.out_path + ".tmp";
    {
        std::ofstream ofs(tmp_out);
        ofs << "{\n"
            << "  \"n_min\": " << cfg.n_min << ",\n"
            << "  \"n_max\": " << cfg.n_max << ",\n"
            << "  \"threads\": " << actual_threads << ",\n"
            << "  \"wall_sec\": " << wall_sec << ",\n"
            << "  \"total_evals\": " << total_evals.load() << ",\n"
            << "  \"counterexample_found\": " << (found_ce.load() ? "true" : "false") << ",\n"
            << "  \"min_score_per_n\": {\n";
        std::size_t n_idx = 0;
        for (const auto& kv : min_score_per_n) {
            ofs << "    \"" << kv.first << "\": " << kv.second
                << (++n_idx < min_score_per_n.size() ? "," : "") << "\n";
        }
        ofs << "  },\n"
            << "  \"pareto_frontier\": [\n";
        std::size_t p_idx = 0;
        for (const auto& kv : pareto) {
            const auto& e = kv.second;
            ofs << "    {\"n\": " << e.n
                << ", \"p\": " << e.p
                << ", \"b\": " << e.b
                << ", \"f\": " << e.f
                << ", \"score\": " << e.score
                << ", \"m\": " << e.m
                << ", \"edges\": [";
            for (std::size_t j = 0; j < e.edges.size(); ++j) {
                if (j > 0) ofs << ", ";
                ofs << "[" << e.edges[j].first << ", " << e.edges[j].second << "]";
            }
            ofs << "]}" << (++p_idx < pareto.size() ? "," : "") << "\n";
        }
        ofs << "  ]\n}\n";
        ofs.flush();
    }
    std::filesystem::rename(tmp_out, cfg.out_path);

    std::cout << "[tabu] n=[" << cfg.n_min << "," << cfg.n_max << "] evals=" << total_evals.load()
              << " wall=" << wall_sec << "s pareto_entries=" << pareto.size() << "\n";
    for (const auto& kv : min_score_per_n) {
        std::cout << "  n=" << kv.first << " min_score=" << kv.second << "\n";
    }
    return 0;
}
