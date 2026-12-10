#include "oracle_core.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cctype>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <thread>
#include <unistd.h>
#include <vector>

namespace wotw189 {
namespace {

using GraphMasks = std::array<std::uint64_t, 64>;

struct SearchConfig {
    int n = 16;
    int slack = 0;
    int threads = 4;
    int steps = 50000;
    double time_sec = 0.0;
    std::uint64_t seed = 42ULL;
    bool allow_diam2 = false;
    bool no_ej = false;
    bool self_test = false;
    std::string seed_file;
    std::string verifier_path = "verifier/verify_189.py";
    std::string python_bin = ".venv/bin/python";
    std::string results_dir = "results";
};

inline void toggle_edge(GraphMasks& adj, int u, int v) noexcept {
    adj[u] ^= (std::uint64_t{1} << v);
    adj[v] ^= (std::uint64_t{1} << u);
}

inline bool has_edge(const GraphMasks& adj, int u, int v) noexcept {
    return ((adj[u] >> v) & 1ULL) != 0ULL;
}

int count_components_excluding(const GraphMasks& adj, int n, std::uint64_t cut_mask) noexcept {
    const std::uint64_t all_mask = all_vertices_mask(n);
    std::uint64_t rem = all_mask & ~cut_mask;
    int comps = 0;
    while (rem != 0ULL) {
        ++comps;
        int start = std::countr_zero(rem);
        std::uint64_t seen = std::uint64_t{1} << start;
        std::uint64_t frontier = seen;
        while (frontier != 0ULL) {
            std::uint64_t next_f = 0ULL;
            std::uint64_t f = frontier;
            while (f != 0ULL) {
                int u = std::countr_zero(f);
                f &= f - 1ULL;
                next_f |= adj[u] & rem & ~seen;
            }
            seen |= next_f;
            frontier = next_f;
        }
        rem &= ~seen;
    }
    return comps;
}

struct SurrogateEval {
    int posa_hits;
    int best_cut_margin;
    int low_deg_cnt;
    double score;
};

SurrogateEval evaluate_surrogate(
    const GraphMasks& adj,
    int n,
    int d2,
    std::uint64_t rng_seed
) {
    const std::uint64_t all_mask = all_vertices_mask(n);
    int posa = count_posa_ham_successes(adj.data(), n, 32, rng_seed);

    std::array<std::pair<int, int>, 64> deg_v{};
    int low_deg_cnt = 0;
    for (int v = 0; v < n; ++v) {
        int d = std::popcount(adj[v] & all_mask);
        deg_v[v] = {d, v};
        if (d <= d2) {
            ++low_deg_cnt;
        }
    }
    std::sort(deg_v.begin(), deg_v.begin() + n, [](const auto& a, const auto& b) {
        return a.first > b.first;
    });

    int max_k = std::min(n - 3, std::max(2, std::min(n / 2, d2 + 2)));
    int best_margin = -n;
    std::uint64_t cut_mask = 0ULL;
    for (int k = 1; k <= max_k; ++k) {
        cut_mask |= (std::uint64_t{1} << deg_v[k - 1].second);
        if (k >= 2) {
            int comps = count_components_excluding(adj, n, cut_mask);
            int margin = comps - k;  // >= 2 means non-traceable cut
            if (margin > best_margin) {
                best_margin = margin;
            }
        }
    }

    // Lower score = closer to non-traceable
    double score = static_cast<double>(posa) * 100.0
        - static_cast<double>(best_margin) * 12.0
        - static_cast<double>(low_deg_cnt) * 0.5;
    return {posa, best_margin, low_deg_cnt, score};
}

bool is_hard_feasible(
    const GraphMasks& adj,
    const SearchConfig& cfg,
    EvenEvalResult& out_ev
) {
    out_ev = eval_even_excess_cpp(adj.data(), cfg.n);
    if (!out_ev.connected) {
        return false;
    }
    int min_diam = cfg.allow_diam2 ? 2 : 3;
    if (out_ev.diam < min_diam) {
        return false;
    }
    if (out_ev.d1 < 2) {
        return false;
    }
    if (cfg.slack == 0 && !cfg.no_ej && out_ev.d2 > (cfg.n - 4) / 2) {
        return false;
    }
    if (out_ev.max_even > out_ev.d2 + 1 + cfg.slack) {
        return false;
    }
    int art = -1;
    std::uint64_t comp_a = 0ULL;
    if (check_2connected_cut(adj.data(), cfg.n, &art, &comp_a) != 1) {
        return false;
    }
    return true;
}

double repair_penalty(const GraphMasks& adj, const SearchConfig& cfg) {
    EvenEvalResult ev = eval_even_excess_cpp(adj.data(), cfg.n);
    if (!ev.connected) {
        return 1e6;
    }
    int min_diam = cfg.allow_diam2 ? 2 : 3;
    double pen = 0.0;
    int art = -1;
    std::uint64_t comp_a = 0ULL;
    if (check_2connected_cut(adj.data(), cfg.n, &art, &comp_a) != 1) {
        pen += 10000.0;
    }
    if (ev.diam < min_diam) {
        pen += static_cast<double>(min_diam - ev.diam) * 5000.0;
    }
    if (ev.d1 < 2) {
        pen += static_cast<double>(2 - ev.d1) * 2000.0;
    }
    if (cfg.slack == 0 && !cfg.no_ej && ev.d2 > (cfg.n - 4) / 2) {
        pen += static_cast<double>(ev.d2 - (cfg.n - 4) / 2) * 1500.0;
    }
    int rhs = ev.d2 + 1 + cfg.slack;
    if (ev.max_even > rhs) {
        pen += static_cast<double>(ev.max_even - rhs) * 200.0 + static_cast<double>(ev.sum_excess) * 10.0;
    }
    return pen;
}

GraphMasks generate_dense_hub_graph(int n, int slack, bool no_ej, std::mt19937_64& rng) {
    GraphMasks adj{};
    if (n >= 14) {
        // Exact C_7 blow-up (H_0)-feasible 2-connected diam=3 seed family for all n >= 14:
        // Place extra n%7 vertices into consecutive parts so max(|V_{i+2}|+|V_{i+5}|) stays minimal.
        std::vector<int> perm(n);
        std::iota(perm.begin(), perm.end(), 0);
        std::shuffle(perm.begin(), perm.end(), rng);

        int base = n / 7;
        int rem = n % 7;
        std::array<std::vector<int>, 7> parts;
        int idx = 0;
        for (int b = 0; b < 7; ++b) {
            int sz = base + (b < rem ? 1 : 0);
            for (int k = 0; k < sz; ++k) {
                parts[static_cast<std::size_t>(b)].push_back(perm[static_cast<std::size_t>(idx++)]);
            }
        }
        for (int b = 0; b < 7; ++b) {
            const auto& cur_p = parts[static_cast<std::size_t>(b)];
            const auto& nxt_p = parts[static_cast<std::size_t>((b + 1) % 7)];
            for (std::size_t i = 0; i < cur_p.size(); ++i) {
                for (std::size_t j = i + 1; j < cur_p.size(); ++j) {
                    toggle_edge(adj, cur_p[i], cur_p[j]);
                }
                for (int v : nxt_p) {
                    toggle_edge(adj, cur_p[i], v);
                }
            }
        }

        // Random valid edge thinning while preserving (H_s), diam>=3, 2-connected
        SearchConfig tmp_cfg;
        tmp_cfg.n = n;
        tmp_cfg.slack = slack;
        tmp_cfg.no_ej = no_ej;
        EvenEvalResult ev{};
        if (is_hard_feasible(adj, tmp_cfg, ev)) {
            std::vector<std::pair<int, int>> edges;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (has_edge(adj, u, v)) {
                        edges.emplace_back(u, v);
                    }
                }
            }
            std::shuffle(edges.begin(), edges.end(), rng);
            int limit = std::min<int>(static_cast<int>(edges.size()), n * 2);
            for (int i = 0; i < limit; ++i) {
                auto [u, v] = edges[static_cast<std::size_t>(i)];
                toggle_edge(adj, u, v);
                if (!is_hard_feasible(adj, tmp_cfg, ev)) {
                    toggle_edge(adj, u, v);
                }
            }
            return adj;
        }
        adj.fill(0ULL);
    }

    int lo_d2 = std::max(2, n / 4);
    int hi_d2 = (slack == 0 && !no_ej) ? std::max(lo_d2, (n - 4) / 2) : std::max(lo_d2, n - 4);
    if (lo_d2 > hi_d2) {
        lo_d2 = hi_d2;
    }
    std::uniform_int_distribution<int> d2_dist(lo_d2, hi_d2);
    int target_d2 = d2_dist(rng);

    int max_hubs = std::max(2, std::min(n - 3, target_d2 + 1));
    int min_hubs = std::min(2, max_hubs);
    std::uniform_int_distribution<int> h_dist(min_hubs, max_hubs);
    int num_hubs = h_dist(rng);

    std::uniform_real_distribution<double> frac_dist(0.55, 0.85);
    int hub_deg = std::clamp(static_cast<int>(std::llround(frac_dist(rng) * n)), target_d2, n - 2);

    // Shuffle vertex roles
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    std::shuffle(perm.begin(), perm.end(), rng);

    // Build cycle backbone first for connectivity
    for (int i = 0; i < n; ++i) {
        toggle_edge(adj, perm[i], perm[(i + 1) % n]);
    }

    // Reserve two distant non-adjacent low-degree vertices (perm[0] and perm[n/2]) to encourage diam >= 3
    int far_a = perm[0];
    int far_b = perm[n / 2];

    // Connect hubs densely (avoiding connecting both far_a and far_b to all hubs)
    for (int hi = 1; hi <= num_hubs; ++hi) {
        int h = perm[hi];
        std::vector<int> cands;
        for (int v = 0; v < n; ++v) {
            if (v != h && !has_edge(adj, h, v)) {
                cands.push_back(v);
            }
        }
        std::shuffle(cands.begin(), cands.end(), rng);
        for (int v : cands) {
            if (std::popcount(adj[h]) >= hub_deg) {
                break;
            }
            if ((v == far_a && has_edge(adj, far_b, h)) || (v == far_b && has_edge(adj, far_a, h))) {
                continue;
            }
            toggle_edge(adj, h, v);
        }
    }

    // Raise non-hub degrees toward target_d2 while keeping far_a and far_b at distance >= 3 when possible
    for (int idx = 0; idx < n; ++idx) {
        int u = perm[idx];
        int target = (u == far_a) ? std::max(2, target_d2 - 1) : target_d2;
        std::vector<int> cands;
        for (int v = 0; v < n; ++v) {
            if (v != u && !has_edge(adj, u, v)) {
                cands.push_back(v);
            }
        }
        std::shuffle(cands.begin(), cands.end(), rng);
        for (int v : cands) {
            if (std::popcount(adj[u]) >= target) {
                break;
            }
            if ((u == far_a && v == far_b) || (u == far_b && v == far_a)) {
                continue;
            }
            if ((u == far_a && has_edge(adj, far_b, v)) || (v == far_a && has_edge(adj, far_b, u))) {
                continue;
            }
            if ((u == far_b && has_edge(adj, far_a, v)) || (v == far_b && has_edge(adj, far_a, u))) {
                continue;
            }
            toggle_edge(adj, u, v);
        }
    }
    return adj;
}

bool greedy_repair_to_feasible(
    GraphMasks& adj,
    const SearchConfig& cfg,
    std::mt19937_64& rng,
    int max_iters = 4000
) {
    EvenEvalResult ev{};
    if (is_hard_feasible(adj, cfg, ev)) {
        return true;
    }
    double cur_pen = repair_penalty(adj, cfg);
    std::uniform_int_distribution<int> v_dist(0, cfg.n - 1);
    std::uniform_real_distribution<double> u01(0.0, 1.0);

    for (int step = 0; step < max_iters; ++step) {
        int u = v_dist(rng);
        int v = v_dist(rng);
        if (u == v) {
            continue;
        }
        toggle_edge(adj, u, v);
        double nxt_pen = repair_penalty(adj, cfg);
        if (nxt_pen == 0.0) {
            return true;
        }
        double temp = std::max(0.5, 50.0 * (1.0 - static_cast<double>(step) / max_iters));
        if (nxt_pen <= cur_pen || u01(rng) < std::exp((cur_pen - nxt_pen) / temp)) {
            cur_pen = nxt_pen;
        } else {
            toggle_edge(adj, u, v);
        }
    }
    return is_hard_feasible(adj, cfg, ev);
}

bool parse_int_strict(const char* s, int& out) {
    if (s == nullptr || *s == '\0') return false;
    const char* end = s + std::strlen(s);
    auto [ptr, ec] = std::from_chars(s, end, out);
    return ec == std::errc{} && ptr == end;
}

bool parse_u64_strict(const char* s, std::uint64_t& out) {
    if (s == nullptr || *s == '\0') return false;
    const char* end = s + std::strlen(s);
    auto [ptr, ec] = std::from_chars(s, end, out);
    return ec == std::errc{} && ptr == end;
}

bool parse_double_strict(const char* s, double& out) {
    if (s == nullptr || *s == '\0') return false;
    char* end = nullptr;
    errno = 0;
    double val = std::strtod(s, &end);
    if (errno != 0 || end != s + std::strlen(s) || !std::isfinite(val)) {
        return false;
    }
    out = val;
    return true;
}

std::string trim_ascii(const std::string& s) {
    std::size_t start = 0;
    while (start < s.size() && std::isspace(static_cast<unsigned char>(s[start]))) ++start;
    std::size_t stop = s.size();
    while (stop > start && std::isspace(static_cast<unsigned char>(s[stop - 1]))) --stop;
    return s.substr(start, stop - start);
}

std::vector<GraphMasks> load_seeds(const std::string& path, int target_n) {
    std::vector<GraphMasks> out;
    if (path.empty() || target_n < 1 || target_n > 64) {
        return out;
    }
    std::ifstream fh(path);
    if (!fh) {
        return out;
    }
    const std::uint64_t valid_mask = all_vertices_mask(target_n);
    std::string line;
    while (std::getline(fh, line)) {
        auto n_pos = line.find("\"n\"");
        auto m_pos = line.find("\"adj_masks\"");
        if (n_pos == std::string::npos || m_pos == std::string::npos) {
            continue;
        }
        auto colon = line.find(':', n_pos);
        if (colon == std::string::npos) {
            continue;
        }
        std::size_t num_start = colon + 1;
        while (num_start < line.size() && std::isspace(static_cast<unsigned char>(line[num_start]))) {
            ++num_start;
        }
        int parsed_n = -1;
        auto [n_ptr, n_ec] = std::from_chars(
            line.data() + num_start, line.data() + line.size(), parsed_n);
        if (n_ec != std::errc{} || parsed_n != target_n) {
            continue;
        }
        auto lbr = line.find('[', m_pos);
        auto rbr = line.find(']', lbr);
        if (lbr == std::string::npos || rbr == std::string::npos) {
            continue;
        }
        GraphMasks gm{};
        std::string inner = line.substr(lbr + 1, rbr - lbr - 1);
        std::stringstream ss(inner);
        std::string tok;
        int idx = 0;
        bool bad_mask = false;
        while (std::getline(ss, tok, ',')) {
            if (idx >= target_n) {
                bad_mask = true;
                break;
            }
            std::string trimmed = trim_ascii(tok);
            std::uint64_t val = 0;
            if (!parse_u64_strict(trimmed.c_str(), val) || (val & ~valid_mask) != 0ULL
                || ((val >> idx) & 1ULL) != 0ULL) {
                bad_mask = true;
                break;
            }
            gm[idx++] = val;
        }
        if (!bad_mask && idx == target_n) {
            out.push_back(gm);
        }
    }
    return out;
}

std::string build_graph_json(const GraphMasks& adj, int n) {
    std::ostringstream os;
    os << "{\"n\":" << n << ",\"edges\":[";
    bool first = true;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (has_edge(adj, u, v)) {
                if (!first) {
                    os << ',';
                }
                os << '[' << u << ',' << v << ']';
                first = false;
            }
        }
    }
    os << "]}\n";
    return os.str();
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

bool invoke_verifier_and_save(
    const GraphMasks& adj,
    const SearchConfig& cfg,
    int thread_id
) {
    (void)thread_id;
    std::error_code ec;
    std::filesystem::create_directories(cfg.results_dir, ec);

    std::string cand_tmpl = cfg.results_dir + "/cand_dense_XXXXXX";
    std::vector<char> cand_buf(cand_tmpl.begin(), cand_tmpl.end());
    cand_buf.push_back('\0');
    int cand_fd = ::mkstemp(cand_buf.data());
    if (cand_fd < 0) {
        return false;
    }
    std::string cand_tmp(cand_buf.data());
    bool wrote_cand = write_all_fd(cand_fd, build_graph_json(adj, cfg.n));
    ::close(cand_fd);
    if (!wrote_cand) {
        std::filesystem::remove(cand_tmp, ec);
        return false;
    }

    std::string out_tmpl = cfg.results_dir + "/ver_dense_XXXXXX";
    std::vector<char> out_buf(out_tmpl.begin(), out_tmpl.end());
    out_buf.push_back('\0');
    int out_fd = ::mkstemp(out_buf.data());
    if (out_fd < 0) {
        std::filesystem::remove(cand_tmp, ec);
        return false;
    }
    std::string out_tmp(out_buf.data());

    std::string py = std::filesystem::exists(cfg.python_bin, ec) ? cfg.python_bin : "python3";
    std::string vp = cfg.verifier_path;
    std::string flag_in = "--input";
    std::string flag_slack = "--slack";
    std::string slack_val = std::to_string(cfg.slack);
    std::string flag_diam2 = "--allow-diam2-for-testing";
    std::string flag_json = "--json";

    pid_t pid = ::fork();
    if (pid < 0) {
        ::close(out_fd);
        std::filesystem::remove(cand_tmp, ec);
        std::filesystem::remove(out_tmp, ec);
        return false;
    }
    if (pid == 0) {
        if (::dup2(out_fd, STDOUT_FILENO) < 0) {
            ::_exit(127);
        }
        ::close(out_fd);
        std::vector<char*> argv = {
            py.data(),
            vp.data(),
            flag_in.data(),
            cand_tmp.data(),
            flag_slack.data(),
            slack_val.data(),
        };
        if (cfg.allow_diam2) {
            argv.push_back(flag_diam2.data());
        }
        argv.push_back(flag_json.data());
        argv.push_back(nullptr);
        ::execvp(py.c_str(), argv.data());
        ::_exit(127);
    }

    ::close(out_fd);
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            std::filesystem::remove(cand_tmp, ec);
            std::filesystem::remove(out_tmp, ec);
            return false;
        }
    }
    std::filesystem::remove(cand_tmp, ec);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        std::filesystem::remove(out_tmp, ec);
        return false;
    }

    std::string final_name = (cfg.slack == 0 && !cfg.allow_diam2 && !cfg.no_ej)
        ? (cfg.results_dir + "/COUNTEREXAMPLE_FOUND.json")
        : (cfg.results_dir + "/dense_witness_n" + std::to_string(cfg.n)
            + "_s" + std::to_string(cfg.slack) + ".json");
    std::filesystem::rename(out_tmp, final_name, ec);
    if (ec) {
        std::filesystem::remove(out_tmp, ec);
        return false;
    }
    if (cfg.slack == 0 && !cfg.allow_diam2 && !cfg.no_ej) {
        std::cout << "[CONFIRMED COUNTEREXAMPLE] n=" << cfg.n
                  << " saved to " << final_name << std::endl;
    } else {
        std::cout << "[CONFIRMED WITNESS] n=" << cfg.n << " slack=" << cfg.slack
                  << " saved to " << final_name << std::endl;
    }
    return true;
}

struct ThreadStats {
    std::uint64_t steps_done = 0;
    std::uint64_t feasible_accepted = 0;
    std::uint64_t exact_checks = 0;
    int min_posa = 32;
    int max_cut_margin = -64;
    double best_score = 1e9;
};

void worker_run(
    int tid,
    const SearchConfig& cfg,
    const std::vector<GraphMasks>& seeds,
    std::atomic<bool>& stop_flag,
    std::atomic<bool>& found_flag,
    std::mutex& io_mutex,
    ThreadStats& stats
) {
    std::mt19937_64 rng(cfg.seed + static_cast<std::uint64_t>(tid) * 0x9E3779B97F4A7C15ULL);
    auto t_start = std::chrono::steady_clock::now();

    GraphMasks cur{};
    EvenEvalResult cur_ev{};
    bool initialized = false;
    if (!seeds.empty()) {
        cur = seeds[static_cast<std::size_t>(tid) % seeds.size()];
        initialized = greedy_repair_to_feasible(cur, cfg, rng);
    }
    for (int attempt = 0; !initialized && attempt < 200 && !stop_flag.load(std::memory_order_relaxed); ++attempt) {
        cur = generate_dense_hub_graph(cfg.n, cfg.slack, cfg.no_ej, rng);
        initialized = greedy_repair_to_feasible(cur, cfg, rng);
    }
    if (!initialized || !is_hard_feasible(cur, cfg, cur_ev)) {
        return;
    }

    SurrogateEval cur_sur = evaluate_surrogate(cur, cfg.n, cur_ev.d2, rng());
    stats.min_posa = std::min(stats.min_posa, cur_sur.posa_hits);
    stats.max_cut_margin = std::max(stats.max_cut_margin, cur_sur.best_cut_margin);
    stats.best_score = std::min(stats.best_score, cur_sur.score);

    auto check_exact_hit = [&](const GraphMasks& cand) -> bool {
        ++stats.exact_checks;
        std::vector<int> path;
        if (!exact_ham_path(cand.data(), cfg.n, path)) {
            std::lock_guard<std::mutex> lock(io_mutex);
            if (!found_flag.load()) {
                if (invoke_verifier_and_save(cand, cfg, tid)) {
                    found_flag.store(true);
                    stop_flag.store(true);
                    return true;
                }
            }
        }
        return false;
    };

    if (cur_sur.posa_hits == 0 && check_exact_hit(cur)) {
        return;
    }

    constexpr int kTabuSize = 16;
    std::array<std::uint64_t, kTabuSize> tabu_hashes{};
    int tabu_idx = 0;

    std::uniform_int_distribution<int> v_dist(0, cfg.n - 1);
    std::uniform_int_distribution<int> move_dist(0, 99);
    std::uniform_real_distribution<double> u01(0.0, 1.0);

    for (int step = 0; step < cfg.steps && !stop_flag.load(std::memory_order_relaxed); ++step) {
        if (cfg.time_sec > 0.0 && (step & 63) == 0) {
            double elapsed = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t_start
            ).count();
            if (elapsed >= cfg.time_sec) {
                break;
            }
        }
        ++stats.steps_done;

        // Build candidate move and track toggles cleanly for O(1) rollback
        std::array<std::pair<int, int>, 4> toggles{};
        int tcnt = 0;
        int mtype = move_dist(rng);

        if (mtype < 40) {
            int u = v_dist(rng);
            int v = v_dist(rng);
            if (u == v) {
                continue;
            }
            if (u > v) {
                std::swap(u, v);
            }
            toggles[tcnt++] = {u, v};
        } else if (mtype < 80) {
            // Degree-preserving 2-switch: edges (a,b),(c,d) -> (a,c),(b,d)
            int a = v_dist(rng);
            std::uint64_t na = cur[a];
            if (na == 0ULL) {
                continue;
            }
            int b = v_dist(rng);
            if (!has_edge(cur, a, b)) {
                // Pick random neighbor of a
                int k = static_cast<int>(rng() % static_cast<std::uint64_t>(std::popcount(na)));
                std::uint64_t tmp = na;
                while (k-- > 0) {
                    tmp &= tmp - 1ULL;
                }
                b = std::countr_zero(tmp);
            }
            int c = v_dist(rng);
            std::uint64_t nc = cur[c];
            if (c == a || c == b || nc == 0ULL) {
                continue;
            }
            int d = v_dist(rng);
            if (!has_edge(cur, c, d)) {
                int k = static_cast<int>(rng() % static_cast<std::uint64_t>(std::popcount(nc)));
                std::uint64_t tmp = nc;
                while (k-- > 0) {
                    tmp &= tmp - 1ULL;
                }
                d = std::countr_zero(tmp);
            }
            if (d == a || d == b || d == c) {
                continue;
            }
            if (has_edge(cur, a, c) || has_edge(cur, b, d)) {
                continue;
            }
            toggles[tcnt++] = {std::min(a, b), std::max(a, b)};
            toggles[tcnt++] = {std::min(c, d), std::max(c, d)};
            toggles[tcnt++] = {std::min(a, c), std::max(a, c)};
            toggles[tcnt++] = {std::min(b, d), std::max(b, d)};
        } else {
            // General 2-edge move: 1 edge removed + 1 non-edge added
            int a = v_dist(rng);
            int b = v_dist(rng);
            int c = v_dist(rng);
            int d = v_dist(rng);
            if (a == b || c == d) {
                continue;
            }
            if (!has_edge(cur, a, b) || has_edge(cur, c, d)) {
                continue;
            }
            if (std::min(a, b) == std::min(c, d) && std::max(a, b) == std::max(c, d)) {
                continue;
            }
            toggles[tcnt++] = {std::min(a, b), std::max(a, b)};
            toggles[tcnt++] = {std::min(c, d), std::max(c, d)};
        }

        std::uint64_t move_hash = 0x123456789ABCDEF0ULL;
        for (int i = 0; i < tcnt; ++i) {
            toggle_edge(cur, toggles[i].first, toggles[i].second);
            move_hash ^= (static_cast<std::uint64_t>(toggles[i].first) * 131ULL
                + static_cast<std::uint64_t>(toggles[i].second)) << (i * 12);
        }

        bool is_tabu = false;
        for (std::uint64_t h : tabu_hashes) {
            if (h == move_hash) {
                is_tabu = true;
                break;
            }
        }

        EvenEvalResult nxt_ev{};
        bool feasible = !is_tabu && is_hard_feasible(cur, cfg, nxt_ev);
        if (!feasible) {
            for (int i = 0; i < tcnt; ++i) {
                toggle_edge(cur, toggles[i].first, toggles[i].second);
            }
            continue;
        }

        ++stats.feasible_accepted;
        SurrogateEval nxt_sur = evaluate_surrogate(cur, cfg.n, nxt_ev.d2, rng());
        stats.min_posa = std::min(stats.min_posa, nxt_sur.posa_hits);
        stats.max_cut_margin = std::max(stats.max_cut_margin, nxt_sur.best_cut_margin);
        stats.best_score = std::min(stats.best_score, nxt_sur.score);

        if (nxt_sur.posa_hits == 0 && check_exact_hit(cur)) {
            return;
        }

        double progress = (cfg.time_sec > 0.0)
            ? std::min(1.0, std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t_start).count() / cfg.time_sec)
            : (static_cast<double>(step) / std::max(1, cfg.steps));
        double temp = std::max(0.25, 25.0 * (1.0 - progress));
        double delta = nxt_sur.score - cur_sur.score;

        if (delta <= 0.0 || u01(rng) < std::exp(-delta / temp)) {
            cur_ev = nxt_ev;
            cur_sur = nxt_sur;
            tabu_hashes[tabu_idx] = move_hash;
            tabu_idx = (tabu_idx + 1) % kTabuSize;
        } else {
            for (int i = 0; i < tcnt; ++i) {
                toggle_edge(cur, toggles[i].first, toggles[i].second);
            }
        }
    }
}

bool run_self_test(const SearchConfig& base_cfg) {
    // Self-test on n=10, slack=1 (and verify infeasible move rejection & ASan cleanliness)
    SearchConfig cfg = base_cfg;
    cfg.n = 10;
    cfg.slack = 1;
    cfg.threads = 2;
    cfg.steps = 3000;
    cfg.time_sec = 3.0;
    cfg.no_ej = false;

    std::mt19937_64 rng(12345ULL);
    GraphMasks g = generate_dense_hub_graph(cfg.n, cfg.slack, cfg.no_ej, rng);
    bool repaired = greedy_repair_to_feasible(g, cfg, rng);
    if (!repaired) {
        std::cerr << "[SELF-TEST FAIL] Could not repair random n=10 graph to feasible manifold\n";
        return false;
    }
    EvenEvalResult ev{};
    if (!is_hard_feasible(g, cfg, ev)) {
        std::cerr << "[SELF-TEST FAIL] Repaired graph failed hard feasibility check\n";
        return false;
    }
    SurrogateEval sur = evaluate_surrogate(g, cfg.n, ev.d2, 999ULL);
    if (sur.posa_hits < 0 || sur.posa_hits > 32) {
        std::cerr << "[SELF-TEST FAIL] Invalid posa_hits\n";
        return false;
    }

    // Also run short multi-threaded search on n=16, slack=0
    SearchConfig cfg16 = base_cfg;
    cfg16.n = 16;
    cfg16.slack = 0;
    cfg16.threads = 2;
    cfg16.steps = 400;
    cfg16.time_sec = 2.0;

    std::atomic<bool> stop{false};
    std::atomic<bool> found{false};
    std::mutex mu;
    std::vector<ThreadStats> tstats(static_cast<std::size_t>(cfg16.threads));
    std::vector<std::thread> workers;
    for (int t = 0; t < cfg16.threads; ++t) {
        workers.emplace_back(
            worker_run, t, std::cref(cfg16), std::vector<GraphMasks>{},
            std::ref(stop), std::ref(found), std::ref(mu), std::ref(tstats[t])
        );
    }
    for (auto& w : workers) {
        w.join();
    }
    if (tstats[0].feasible_accepted == 0 && tstats[1].feasible_accepted == 0) {
        std::cerr << "[SELF-TEST FAIL] Zero feasible moves accepted on n=16\n";
        return false;
    }
    std::cout << "[SELF-TEST PASSED] engine_dense_sample passed n=10/16 manifold tests\n";
    return true;
}

}  // namespace
}  // namespace wotw189

int main(int argc, char** argv) {
    wotw189::SearchConfig cfg;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const std::string& flag) -> const char* {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << flag << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        auto need_int = [&](const std::string& flag) -> int {
            int val = 0;
            if (!wotw189::parse_int_strict(need_val(flag), val)) {
                std::cerr << "Invalid integer for " << flag << "\n";
                std::exit(2);
            }
            return val;
        };
        if (arg == "--n") {
            cfg.n = need_int(arg);
        } else if (arg == "--slack") {
            cfg.slack = need_int(arg);
        } else if (arg == "--threads") {
            cfg.threads = need_int(arg);
        } else if (arg == "--steps") {
            cfg.steps = need_int(arg);
        } else if (arg == "--time") {
            if (!wotw189::parse_double_strict(need_val(arg), cfg.time_sec) || cfg.time_sec < 0.0) {
                std::cerr << "Invalid non-negative number for --time\n";
                return 2;
            }
        } else if (arg == "--seed") {
            if (!wotw189::parse_u64_strict(need_val(arg), cfg.seed)) {
                std::cerr << "Invalid unsigned integer for --seed\n";
                return 2;
            }
        } else if (arg == "--seed-file") {
            cfg.seed_file = need_val(arg);
        } else if (arg == "--verifier") {
            cfg.verifier_path = need_val(arg);
        } else if (arg == "--results-dir") {
            cfg.results_dir = need_val(arg);
        } else if (arg == "--allow-diam2") {
            cfg.allow_diam2 = true;
        } else if (arg == "--no-ej") {
            cfg.no_ej = true;
        } else if (arg == "--self-test") {
            cfg.self_test = true;
        } else {
            std::cerr << "Unknown option: " << arg << "\n";
            return 2;
        }
    }

    if (cfg.self_test) {
        return wotw189::run_self_test(cfg) ? 0 : 1;
    }
    if (cfg.n < 6 || cfg.n > 64 || cfg.threads < 1) {
        std::cerr << "Invalid n or threads\n";
        return 2;
    }

    auto seeds = wotw189::load_seeds(cfg.seed_file, cfg.n);
    std::atomic<bool> stop_flag{false};
    std::atomic<bool> found_flag{false};
    std::mutex io_mutex;
    std::vector<wotw189::ThreadStats> stats(static_cast<std::size_t>(cfg.threads));
    std::vector<std::thread> workers;

    auto t0 = std::chrono::steady_clock::now();
    for (int t = 0; t < cfg.threads; ++t) {
        workers.emplace_back(
            wotw189::worker_run,
            t,
            std::cref(cfg),
            std::cref(seeds),
            std::ref(stop_flag),
            std::ref(found_flag),
            std::ref(io_mutex),
            std::ref(stats[static_cast<std::size_t>(t)])
        );
    }
    for (auto& w : workers) {
        w.join();
    }
    double wall = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    std::uint64_t total_steps = 0;
    std::uint64_t total_feasible = 0;
    std::uint64_t total_exact = 0;
    int min_posa = 32;
    int max_cut_margin = -64;
    double best_score = 1e9;
    for (const auto& s : stats) {
        total_steps += s.steps_done;
        total_feasible += s.feasible_accepted;
        total_exact += s.exact_checks;
        min_posa = std::min(min_posa, s.min_posa);
        max_cut_margin = std::max(max_cut_margin, s.max_cut_margin);
        best_score = std::min(best_score, s.best_score);
    }

    std::cout << "[DENSE-SEARCH] n=" << cfg.n << " slack=" << cfg.slack
              << " threads=" << cfg.threads << " wall=" << wall << "s"
              << " steps=" << total_steps << " feasible_moves=" << total_feasible
              << " exact_checks=" << total_exact << " min_posa=" << min_posa
              << " max_cut_margin=" << max_cut_margin
              << " hit=" << (found_flag.load() ? "YES" : "NO") << "\n";
    return 0;
}
