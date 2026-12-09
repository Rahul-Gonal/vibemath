#include "sieve.hpp"

#include <atomic>
#include <cctype>
#include <csignal>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

volatile std::sig_atomic_t g_signal_stop = 0;

void handle_signal(int /*sig*/) {
    g_signal_stop = 1;
}

std::uint64_t mod_inverse_u64(std::uint64_t a, std::uint64_t m) noexcept {
    __int128 t = 0;
    __int128 new_t = 1;
    __int128 r = static_cast<__int128>(m);
    __int128 new_r = static_cast<__int128>(a % m);
    while (new_r != 0) {
        __int128 q = r / new_r;
        __int128 tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        __int128 tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if (t < 0) {
        t += static_cast<__int128>(m);
    }
    return static_cast<std::uint64_t>(t);
}

struct MaxPrimePower {
    std::uint64_t p = 0;
    std::uint32_t alpha = 0;
    std::uint64_t q = 0;
    std::uint64_t x_q = 0;
};

struct EngineBStats {
    std::uint64_t windows_processed = 0;
    std::uint64_t pruned_lemma1 = 0;
    std::uint64_t pruned_lemma3 = 0;
    std::uint64_t surviving_lower_windows = 0;
    std::uint64_t upper_rejected_lemma2 = 0;
    std::uint64_t stride_steps = 0;
    std::uint64_t crt_windows = 0;
    std::uint64_t candidates_checked = 0;
    std::uint64_t verified_collisions = 0;

    void add(const EngineBStats& o) noexcept {
        windows_processed += o.windows_processed;
        pruned_lemma1 += o.pruned_lemma1;
        pruned_lemma3 += o.pruned_lemma3;
        surviving_lower_windows += o.surviving_lower_windows;
        upper_rejected_lemma2 += o.upper_rejected_lemma2;
        stride_steps += o.stride_steps;
        crt_windows += o.crt_windows;
        candidates_checked += o.candidates_checked;
        verified_collisions += o.verified_collisions;
    }
};

struct EngineBConfig {
    std::uint32_t k = 5;
    std::uint64_t n_start = 0;
    std::uint64_t n_end = 100000000;
    std::uint32_t threads = 0;
    std::string checkpoint_path;
    std::string csv_out_path;
    std::uint64_t checkpoint_interval = 1000000;
    std::uint64_t crt_threshold = 2000;
    std::string counterexample_out = "results/COUNTEREXAMPLE_FOUND.json";
    bool custom_ce_out = false;
    std::string verifier_path = "verifier/verify_677.py";
    bool test_allow_overlap = false;
    bool fresh = false;
    bool quiet = false;
};

struct CheckpointData {
    std::uint32_t k = 0;
    std::uint64_t n_start = 0;
    std::uint64_t n_end = 0;
    std::uint64_t next_n = 0;
    bool completed = false;
    bool test_allow_overlap = false;
    double elapsed_sec = 0.0;
    EngineBStats stats;
};

bool extract_json_u64(const std::string& json, const std::string& key, std::uint64_t& out) {
    std::string pat = "\"" + key + "\"";
    std::size_t pos = json.find(pat);
    if (pos == std::string::npos) {
        return false;
    }
    pos = json.find(':', pos + pat.size());
    if (pos == std::string::npos) {
        return false;
    }
    ++pos;
    while (pos < json.size() && std::isspace(static_cast<unsigned char>(json[pos]))) {
        ++pos;
    }
    if (pos >= json.size() || !std::isdigit(static_cast<unsigned char>(json[pos]))) {
        return false;
    }
    std::size_t end = pos;
    while (end < json.size() && std::isdigit(static_cast<unsigned char>(json[end]))) {
        ++end;
    }
    out = std::stoull(json.substr(pos, end - pos));
    return true;
}

bool extract_json_bool(const std::string& json, const std::string& key, bool& out) {
    std::string pat = "\"" + key + "\"";
    std::size_t pos = json.find(pat);
    if (pos == std::string::npos) {
        return false;
    }
    pos = json.find(':', pos + pat.size());
    if (pos == std::string::npos) {
        return false;
    }
    ++pos;
    while (pos < json.size() && std::isspace(static_cast<unsigned char>(json[pos]))) {
        ++pos;
    }
    if (json.compare(pos, 4, "true") == 0) {
        out = true;
        return true;
    }
    if (json.compare(pos, 5, "false") == 0) {
        out = false;
        return true;
    }
    return false;
}

bool extract_json_double(const std::string& json, const std::string& key, double& out) {
    std::string pat = "\"" + key + "\"";
    std::size_t pos = json.find(pat);
    if (pos == std::string::npos) {
        return false;
    }
    pos = json.find(':', pos + pat.size());
    if (pos == std::string::npos) {
        return false;
    }
    ++pos;
    while (pos < json.size() && std::isspace(static_cast<unsigned char>(json[pos]))) {
        ++pos;
    }
    std::size_t end = pos;
    while (end < json.size() &&
           (std::isdigit(static_cast<unsigned char>(json[end])) || json[end] == '.' ||
            json[end] == '-' || json[end] == '+' || json[end] == 'e' || json[end] == 'E')) {
        ++end;
    }
    if (end == pos) {
        return false;
    }
    out = std::stod(json.substr(pos, end - pos));
    return true;
}

bool load_checkpoint(const std::string& path, CheckpointData& ckpt) {
    std::ifstream ifs(path);
    if (!ifs.is_open()) {
        return false;
    }
    std::ostringstream ss;
    ss << ifs.rdbuf();
    std::string content = ss.str();

    std::uint64_t k_u64 = 0;
    if (!extract_json_u64(content, "k", k_u64)) return false;
    ckpt.k = static_cast<std::uint32_t>(k_u64);
    if (!extract_json_u64(content, "n_start", ckpt.n_start)) return false;
    if (!extract_json_u64(content, "n_end", ckpt.n_end)) return false;
    if (!extract_json_u64(content, "next_n", ckpt.next_n)) return false;
    if (!extract_json_bool(content, "completed", ckpt.completed)) return false;
    if (!extract_json_bool(content, "test_allow_overlap", ckpt.test_allow_overlap)) return false;
    extract_json_double(content, "elapsed_sec", ckpt.elapsed_sec);
    if (!extract_json_u64(content, "windows_processed", ckpt.stats.windows_processed)) return false;
    if (!extract_json_u64(content, "pruned_lemma1", ckpt.stats.pruned_lemma1)) return false;
    if (!extract_json_u64(content, "pruned_lemma3", ckpt.stats.pruned_lemma3)) return false;
    if (!extract_json_u64(content, "surviving_lower_windows", ckpt.stats.surviving_lower_windows)) return false;
    if (!extract_json_u64(content, "upper_rejected_lemma2", ckpt.stats.upper_rejected_lemma2)) return false;
    if (!extract_json_u64(content, "stride_steps", ckpt.stats.stride_steps)) return false;
    if (!extract_json_u64(content, "crt_windows", ckpt.stats.crt_windows)) return false;
    if (!extract_json_u64(content, "candidates_checked", ckpt.stats.candidates_checked)) return false;
    if (!extract_json_u64(content, "verified_collisions", ckpt.stats.verified_collisions)) return false;
    return true;
}

std::string build_checkpoint_json(
    const EngineBConfig& cfg,
    std::uint64_t next_n,
    bool completed,
    double elapsed_sec,
    const EngineBStats& stats) {
    std::ostringstream oss;
    oss << "{\n";
    oss << "  \"engine\": \"engine_b_stride\",\n";
    oss << "  \"k\": " << cfg.k << ",\n";
    oss << "  \"n_start\": " << cfg.n_start << ",\n";
    oss << "  \"n_end\": " << cfg.n_end << ",\n";
    oss << "  \"next_n\": " << next_n << ",\n";
    oss << "  \"completed\": " << (completed ? "true" : "false") << ",\n";
    oss << "  \"test_allow_overlap\": " << (cfg.test_allow_overlap ? "true" : "false") << ",\n";
    oss << "  \"windows_processed\": " << stats.windows_processed << ",\n";
    oss << "  \"pruned_lemma1\": " << stats.pruned_lemma1 << ",\n";
    oss << "  \"pruned_lemma3\": " << stats.pruned_lemma3 << ",\n";
    oss << "  \"surviving_lower_windows\": " << stats.surviving_lower_windows << ",\n";
    oss << "  \"upper_rejected_lemma2\": " << stats.upper_rejected_lemma2 << ",\n";
    oss << "  \"stride_steps\": " << stats.stride_steps << ",\n";
    oss << "  \"crt_windows\": " << stats.crt_windows << ",\n";
    oss << "  \"candidates_checked\": " << stats.candidates_checked << ",\n";
    oss << "  \"verified_collisions\": " << stats.verified_collisions << ",\n";
    oss << "  \"elapsed_sec\": " << std::fixed << std::setprecision(6) << elapsed_sec << ",\n";
    oss << "  \"timestamp_utc\": \"" << erdos677::current_utc_iso8601() << "\"\n";
    oss << "}\n";
    return oss.str();
}

struct ChunkResult {
    bool done = false;
    EngineBStats stats;
};

void process_chunk(
    std::uint64_t chunk_lo,
    std::uint64_t chunk_hi,
    const EngineBConfig& cfg,
    const erdos677::WindowModel& model,
    const std::vector<std::uint8_t>& min_exp_ge_k,
    const std::vector<std::uint32_t>& base_primes,
    erdos677::SegmentedFactorBuffer& buf,
    std::mutex& io_mutex,
    std::atomic<bool>& stop_requested,
    EngineBStats& out_stats) {
    const std::uint32_t k = cfg.k;
    const std::size_t sp_count = model.small_primes.size();

    std::vector<std::uint32_t> sum_v(sp_count, 0);
    std::vector<std::uint8_t> max_e(sp_count, 0);
    std::vector<std::array<std::uint16_t, 64>> freq(sp_count);
    std::vector<std::array<std::uint64_t, 64>> last_x(sp_count);
    for (std::size_t i = 0; i < sp_count; ++i) {
        freq[i].fill(0);
        last_x[i].fill(0);
    }

    std::deque<std::pair<std::uint64_t, std::uint64_t>> reach_deque;

    auto add_element = [&](std::size_t idx, std::uint64_t x) {
        std::uint64_t max_q_ge_k = 0;
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            std::int32_t sidx = model.index_of_small_prime(p);
            if (sidx >= 0) {
                std::size_t si = static_cast<std::size_t>(sidx);
                sum_v[si] += e;
                ++freq[si][e];
                last_x[si][e] = x;
                if (e > max_e[si]) {
                    max_e[si] = static_cast<std::uint8_t>(e);
                }
            } else {
                std::uint64_t q = 1;
                for (std::uint32_t i = 0; i < e; ++i) {
                    q *= p;
                }
                if (q > max_q_ge_k) {
                    max_q_ge_k = q;
                }
            }
        });
        if (max_q_ge_k > 0) {
            std::uint64_t reach = x + max_q_ge_k - k;
            while (!reach_deque.empty() && reach_deque.back().second <= reach) {
                reach_deque.pop_back();
            }
            reach_deque.emplace_back(x, reach);
        }
    };

    auto remove_element = [&](std::size_t idx, std::uint64_t x) {
        if (!reach_deque.empty() && reach_deque.front().first == x) {
            reach_deque.pop_front();
        }
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            std::int32_t sidx = model.index_of_small_prime(p);
            if (sidx >= 0) {
                std::size_t si = static_cast<std::size_t>(sidx);
                sum_v[si] -= e;
                --freq[si][e];
                if (e == max_e[si] && freq[si][e] == 0) {
                    std::uint8_t ne = static_cast<std::uint8_t>(e - 1);
                    while (ne > 0 && freq[si][ne] == 0) {
                        --ne;
                    }
                    max_e[si] = ne;
                }
            }
        });
    };

    buf.factor_range(chunk_lo + 1, chunk_hi + k + 2ULL, base_primes);
    for (std::uint32_t j = 0; j < k; ++j) {
        add_element(j, chunk_lo + 1ULL + j);
    }

    std::vector<MaxPrimePower> m_factors;
    m_factors.reserve(32);
    std::vector<std::uint32_t> max_seen_exp;
    max_seen_exp.reserve(32);
    std::vector<std::uint64_t> crt_u0;
    crt_u0.reserve(2 * k + 1);

    for (std::uint64_t n = chunk_lo; n <= chunk_hi; ++n) {
        if (stop_requested.load(std::memory_order_relaxed)) {
            break;
        }
        ++out_stats.windows_processed;
        const std::size_t n_idx = static_cast<std::size_t>(n - chunk_lo);

        // Lemma 1
        double sum_ln = 0.0;
        for (std::uint32_t j = 0; j < k; ++j) {
            sum_ln += buf.logs[n_idx + j];
        }
        bool d_eq_fact = false;
        std::uint64_t m_max = erdos677::compute_m_max(model, sum_v, max_e, sum_ln, d_eq_fact);
        bool survived = true;
        std::uint64_t max_reach = 0;

        if (d_eq_fact) {
            ++out_stats.pruned_lemma1;
            survived = false;
        } else if ((!cfg.test_allow_overlap && m_max < n + k) ||
                   (cfg.test_allow_overlap && m_max <= n)) {
            ++out_stats.pruned_lemma1;
            survived = false;
        } else if (!cfg.test_allow_overlap) {
            max_reach = reach_deque.empty() ? 0ULL : reach_deque.front().second;
            for (std::size_t si = 0; si < sp_count; ++si) {
                std::uint8_t me = max_e[si];
                if (me >= min_exp_ge_k[si]) {
                    std::uint64_t p = model.small_primes[si];
                    std::uint64_t q = 1;
                    for (std::uint8_t e_i = 0; e_i < me; ++e_i) {
                        q *= p;
                    }
                    std::uint64_t reach = last_x[si][me] + q - k;
                    if (reach > max_reach) {
                        max_reach = reach;
                    }
                }
            }
            if (max_reach > m_max) {
                ++out_stats.pruned_lemma3;
                survived = false;
            }
        }

        if (survived) {
            ++out_stats.surviving_lower_windows;

            // Gather all maximal prime powers of M(n, k).
            m_factors.clear();
            for (std::size_t si = 0; si < sp_count; ++si) {
                std::uint8_t me = max_e[si];
                if (me > 0) {
                    std::uint64_t p = model.small_primes[si];
                    std::uint64_t q = 1;
                    for (std::uint8_t e_i = 0; e_i < me; ++e_i) {
                        q *= p;
                    }
                    std::uint64_t x_q = (q >= k) ? last_x[si][me] : 0ULL;
                    m_factors.push_back(MaxPrimePower{p, me, q, x_q});
                }
            }
            for (std::uint32_t j = 0; j < k; ++j) {
                std::uint64_t x = n + 1ULL + j;
                buf.for_each_prime_power(n_idx + j, base_primes, [&](std::uint64_t p, std::uint32_t e) {
                    if (p >= k) {
                        std::uint64_t q = 1;
                        for (std::uint32_t i = 0; i < e; ++i) {
                            q *= p;
                        }
                        m_factors.push_back(MaxPrimePower{p, e, q, x});
                    }
                });
            }

            // Sort descending by q so largest q1, q2 come first and trial division rejects fast.
            std::sort(m_factors.begin(), m_factors.end(), [](const MaxPrimePower& a, const MaxPrimePower& b) {
                if (a.q != b.q) {
                    return a.q > b.q;
                }
                return a.p > b.p;
            });

            bool has_q1 = (!m_factors.empty() && m_factors[0].q >= k);
            bool has_q2 = (m_factors.size() >= 2 && m_factors[1].q >= k);
            const std::uint64_t m_lo = cfg.test_allow_overlap
                ? (n + 1ULL)
                : std::max(n + k, max_reach);
            const std::uint64_t m_hi = m_max;

            auto y_divides_M = [&](std::uint64_t u_without_q1) -> bool {
                std::uint64_t rem = u_without_q1;
                for (std::size_t i = 1; i < m_factors.size(); ++i) {
                    const std::uint64_t p = m_factors[i].p;
                    if (rem % p == 0) {
                        std::uint32_t cnt = 0;
                        do {
                            rem /= p;
                            ++cnt;
                        } while (rem % p == 0);
                        if (cnt > m_factors[i].alpha) {
                            return false;
                        }
                        if (rem == 1) {
                            return true;
                        }
                    }
                }
                return rem == 1;
            };

            auto test_candidate_m = [&](std::uint64_t m) {
                ++out_stats.candidates_checked;
                if (!cfg.test_allow_overlap) {
                    for (std::uint32_t j = 1; j <= k; ++j) {
                        if (erdos677::is_prime_power_u64(m + j)) {
                            ++out_stats.upper_rejected_lemma2;
                            return;
                        }
                    }
                }

                // Exact verification against m_factors of W(n, k).
                max_seen_exp.assign(m_factors.size(), 0);
                for (std::uint32_t j = 1; j <= k; ++j) {
                    std::uint64_t rem = m + j;
                    for (std::size_t i = 0; i < m_factors.size(); ++i) {
                        const std::uint64_t p = m_factors[i].p;
                        if (rem % p == 0) {
                            std::uint32_t cnt = 0;
                            do {
                                rem /= p;
                                ++cnt;
                            } while (rem % p == 0);
                            if (cnt > m_factors[i].alpha) {
                                return;
                            }
                            if (cnt > max_seen_exp[i]) {
                                max_seen_exp[i] = cnt;
                            }
                            if (rem == 1) {
                                break;
                            }
                        }
                    }
                    if (rem != 1) {
                        return;
                    }
                }
                for (std::size_t i = 0; i < m_factors.size(); ++i) {
                    if (max_seen_exp[i] != m_factors[i].alpha) {
                        return;
                    }
                }

                // Lemma 4: Full independent sorted (prime, max_exponent) comparison + external verifier.
                auto vec_n = erdos677::window_valuation_vector(n, k, base_primes);
                auto vec_m = erdos677::window_valuation_vector(m, k, base_primes);
                if (!erdos677::valuation_vectors_equal(vec_n, vec_m)) {
                    return;
                }

                std::lock_guard<std::mutex> lock(io_mutex);
                bool verified = erdos677::invoke_python_verifier(
                    cfg.verifier_path,
                    n,
                    m,
                    k,
                    cfg.test_allow_overlap,
                    cfg.test_allow_overlap);
                if (!verified) {
                    std::cerr << "[FATAL] Python verifier rejected exact vector match ("
                              << n << ", " << m << ", " << k << ")\n";
                    std::exit(2);
                }
                ++out_stats.verified_collisions;

                if (!cfg.test_allow_overlap || cfg.custom_ce_out) {
                    std::string err;
                    if (!erdos677::write_counterexample_json(
                            cfg.counterexample_out,
                            n,
                            m,
                            k,
                            "engine_b_stride",
                            cfg.verifier_path,
                            cfg.test_allow_overlap,
                            err)) {
                        std::cerr << "[ERROR] Failed writing counterexample JSON: " << err << "\n";
                        std::exit(2);
                    }
                }

                std::cout << "[CONFIRMED COUNTEREXAMPLE] n=" << n
                          << " m=" << m << " k=" << k << "\n";
                if (!cfg.test_allow_overlap) {
                    stop_requested.store(true, std::memory_order_relaxed);
                }
            };

            if (!has_q1) {
                for (std::uint64_t m = m_lo; m <= m_hi; ++m) {
                    test_candidate_m(m);
                }
            } else {
                const std::uint64_t q1 = m_factors[0].q;
                const std::uint64_t p1 = m_factors[0].p;
                const std::uint64_t x_q1 = m_factors[0].x_q;

                const std::uint64_t y_min = cfg.test_allow_overlap
                    ? std::max(x_q1, m_lo + 1ULL)
                    : std::max(x_q1 + q1, m_lo + 1ULL);
                const std::uint64_t y_max = (m_hi > std::numeric_limits<std::uint64_t>::max() - k)
                    ? std::numeric_limits<std::uint64_t>::max()
                    : (m_hi + k);

                if (y_min <= y_max) {
                    const std::uint64_t u_min = static_cast<std::uint64_t>(
                        (static_cast<unsigned __int128>(y_min) + q1 - 1ULL) / q1);
                    const std::uint64_t u_max = y_max / q1;

                    if (u_min <= u_max) {
                        const std::uint64_t t_steps = u_max - u_min + 1ULL;
                        auto eval_y = [&](std::uint64_t y, std::uint64_t u) {
                            if (u % p1 == 0) {
                                return;
                            }
                            if (!y_divides_M(u)) {
                                return;
                            }
                            std::uint64_t m_a = std::max(m_lo, (y >= k) ? (y - k) : 0ULL);
                            std::uint64_t m_b = std::min(m_hi, y - 1ULL);
                            for (std::uint64_t m = m_a; m <= m_b; ++m) {
                                test_candidate_m(m);
                            }
                        };

                        if (has_q2 && t_steps > cfg.crt_threshold) {
                            ++out_stats.crt_windows;
                            const std::uint64_t q2 = m_factors[1].q;
                            const std::uint64_t r = mod_inverse_u64(q1 % q2, q2);
                            crt_u0.clear();
                            const std::int64_t k_signed = static_cast<std::int64_t>(k);
                            for (std::int64_t delta = -(k_signed - 1); delta <= (k_signed - 1); ++delta) {
                                std::uint64_t neg_delta_mod = (delta <= 0)
                                    ? static_cast<std::uint64_t>(-delta)
                                    : (q2 - static_cast<std::uint64_t>(delta));
                                crt_u0.push_back(erdos677::mul_mod_u64(neg_delta_mod % q2, r, q2));
                            }
                            std::sort(crt_u0.begin(), crt_u0.end());
                            crt_u0.erase(std::unique(crt_u0.begin(), crt_u0.end()), crt_u0.end());

                            const std::uint64_t u_rem = u_min % q2;
                            for (std::uint64_t u0 : crt_u0) {
                                std::uint64_t add = (u0 >= u_rem) ? (u0 - u_rem) : (q2 - (u_rem - u0));
                                if (add > u_max - u_min) {
                                    continue;
                                }
                                std::uint64_t u = u_min + add;
                                while (u <= u_max) {
                                    ++out_stats.stride_steps;
                                    eval_y(u * q1, u);
                                    if (u > u_max - q2) {
                                        break;
                                    }
                                    u += q2;
                                }
                            }
                        } else {
                            const std::uint64_t q2 = has_q2 ? m_factors[1].q : 0ULL;
                            for (std::uint64_t u = u_min; u <= u_max; ++u) {
                                ++out_stats.stride_steps;
                                const std::uint64_t y = u * q1;
                                if (u % p1 == 0) {
                                    continue;
                                }
                                if (has_q2) {
                                    std::uint64_t rem2 = y % q2;
                                    if (rem2 >= k && (q2 - rem2) >= k) {
                                        continue;
                                    }
                                }
                                eval_y(y, u);
                            }
                        }
                    }
                }
            }
        }

        if (n < chunk_hi) {
            remove_element(n_idx, n + 1ULL);
            add_element(n_idx + k, n + k + 1ULL);
        }
    }
}

void print_usage(const char* prog) {
    std::cerr << "Usage: " << prog
              << " [--k 5] [--n-start 0] [--n-end 100000000] [--threads 8]"
              << " [--checkpoint path] [--csv-out path] [--checkpoint-interval 1000000]"
              << " [--crt-threshold 2000] [--counterexample-out path]"
              << " [--verifier path] [--test-allow-overlap] [--fresh] [--quiet]\n";
}

bool parse_args(int argc, char** argv, EngineBConfig& cfg) {
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const char* name) -> const char* {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << name << "\n";
                return nullptr;
            }
            return argv[++i];
        };
        if (arg == "--k") {
            const char* v = need_val("--k");
            if (!v) return false;
            cfg.k = static_cast<std::uint32_t>(std::stoul(v));
        } else if (arg == "--n-start") {
            const char* v = need_val("--n-start");
            if (!v) return false;
            cfg.n_start = std::stoull(v);
        } else if (arg == "--n-end") {
            const char* v = need_val("--n-end");
            if (!v) return false;
            cfg.n_end = std::stoull(v);
        } else if (arg == "--threads") {
            const char* v = need_val("--threads");
            if (!v) return false;
            cfg.threads = static_cast<std::uint32_t>(std::stoul(v));
        } else if (arg == "--checkpoint") {
            const char* v = need_val("--checkpoint");
            if (!v) return false;
            cfg.checkpoint_path = v;
        } else if (arg == "--csv-out") {
            const char* v = need_val("--csv-out");
            if (!v) return false;
            cfg.csv_out_path = v;
        } else if (arg == "--checkpoint-interval") {
            const char* v = need_val("--checkpoint-interval");
            if (!v) return false;
            cfg.checkpoint_interval = std::stoull(v);
        } else if (arg == "--crt-threshold") {
            const char* v = need_val("--crt-threshold");
            if (!v) return false;
            cfg.crt_threshold = std::stoull(v);
        } else if (arg == "--counterexample-out") {
            const char* v = need_val("--counterexample-out");
            if (!v) return false;
            cfg.counterexample_out = v;
            cfg.custom_ce_out = true;
        } else if (arg == "--verifier") {
            const char* v = need_val("--verifier");
            if (!v) return false;
            cfg.verifier_path = v;
        } else if (arg == "--test-allow-overlap") {
            cfg.test_allow_overlap = true;
        } else if (arg == "--fresh") {
            cfg.fresh = true;
        } else if (arg == "--quiet") {
            cfg.quiet = true;
        } else if (arg == "--help" || arg == "-h") {
            print_usage(argv[0]);
            std::exit(0);
        } else {
            std::cerr << "Unknown argument: " << arg << "\n";
            return false;
        }
    }
    if (!cfg.test_allow_overlap && cfg.k < 5) {
        std::cerr << "k must be >= 5 unless --test-allow-overlap is set\n";
        return false;
    }
    if (cfg.k < 1 || cfg.n_end < cfg.n_start) {
        std::cerr << "Invalid k or n_start/n_end range\n";
        return false;
    }
    if (cfg.threads == 0) {
        unsigned int hw = std::thread::hardware_concurrency();
        cfg.threads = hw > 0 ? hw : 4;
    }
    if (cfg.checkpoint_interval == 0) {
        cfg.checkpoint_interval = 1000000;
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    EngineBConfig cfg;
    if (!parse_args(argc, argv, cfg)) {
        return 1;
    }

    std::signal(SIGINT, handle_signal);
    std::signal(SIGTERM, handle_signal);

    EngineBStats committed_stats;
    std::uint64_t resume_n = cfg.n_start;
    double prior_elapsed = 0.0;

    if (!cfg.fresh && !cfg.checkpoint_path.empty()) {
        CheckpointData ckpt;
        if (load_checkpoint(cfg.checkpoint_path, ckpt)) {
            if (ckpt.k == cfg.k && ckpt.n_start == cfg.n_start &&
                ckpt.n_end == cfg.n_end && ckpt.test_allow_overlap == cfg.test_allow_overlap) {
                committed_stats = ckpt.stats;
                resume_n = ckpt.next_n;
                prior_elapsed = ckpt.elapsed_sec;
                if (ckpt.completed || resume_n > cfg.n_end) {
                    if (!cfg.quiet) {
                        std::cout << "[engine_b] resumed completed checkpoint k=" << cfg.k
                                  << " range=[" << cfg.n_start << "," << cfg.n_end << "]"
                                  << " processed=" << committed_stats.windows_processed
                                  << " pruned_L1=" << committed_stats.pruned_lemma1
                                  << " pruned_L3=" << committed_stats.pruned_lemma3
                                  << " surviving=" << committed_stats.surviving_lower_windows
                                  << " rej_L2=" << committed_stats.upper_rejected_lemma2
                                  << " verified=" << committed_stats.verified_collisions
                                  << " time=" << std::fixed << std::setprecision(3) << prior_elapsed << "s\n";
                    }
                    return 0;
                }
                if (!cfg.quiet) {
                    std::cout << "[engine_b] resuming from checkpoint next_n=" << resume_n
                              << " (already processed " << committed_stats.windows_processed << " windows)\n";
                }
            }
        }
    }

    const auto t0 = std::chrono::steady_clock::now();

    const std::uint64_t prime_limit = std::max<std::uint64_t>(
        100000ULL, erdos677::isqrt_u64(cfg.n_end + cfg.k + 16ULL) + 100ULL);
    const std::vector<std::uint32_t> base_primes = erdos677::sieve_primes(prime_limit);

    const erdos677::WindowModel model(cfg.k);
    std::vector<std::uint8_t> min_exp_ge_k(model.small_primes.size(), 0);
    for (std::size_t i = 0; i < model.small_primes.size(); ++i) {
        std::uint64_t p = model.small_primes[i];
        std::uint64_t q = p;
        std::uint8_t e = 1;
        while (q < cfg.k) {
            q *= p;
            ++e;
        }
        min_exp_ge_k[i] = e;
    }

    static constexpr std::uint64_t kChunkSize = 32768;
    const std::uint64_t remaining = cfg.n_end - resume_n + 1ULL;
    const std::uint64_t num_chunks = (remaining + kChunkSize - 1ULL) / kChunkSize;

    std::atomic<std::uint64_t> next_chunk{0};
    std::atomic<bool> stop_requested{false};
    std::vector<ChunkResult> chunk_results(static_cast<std::size_t>(num_chunks));
    std::uint64_t contiguous_chunk = 0;
    std::uint64_t last_ckpt_windows = committed_stats.windows_processed;

    std::mutex ckpt_mutex;
    std::mutex io_mutex;

    auto worker_fn = [&]() {
        erdos677::SegmentedFactorBuffer buf;
        buf.resize(kChunkSize + cfg.k + 2ULL);

        while (!stop_requested.load(std::memory_order_relaxed)) {
            if (g_signal_stop != 0) {
                stop_requested.store(true, std::memory_order_relaxed);
                break;
            }
            std::uint64_t cid = next_chunk.fetch_add(1ULL, std::memory_order_relaxed);
            if (cid >= num_chunks) {
                break;
            }
            std::uint64_t chunk_lo = resume_n + cid * kChunkSize;
            std::uint64_t chunk_hi = std::min(cfg.n_end, chunk_lo + kChunkSize - 1ULL);

            EngineBStats local_stats;
            process_chunk(
                chunk_lo,
                chunk_hi,
                cfg,
                model,
                min_exp_ge_k,
                base_primes,
                buf,
                io_mutex,
                stop_requested,
                local_stats);

            bool interrupted_mid_chunk = stop_requested.load(std::memory_order_relaxed);
            if (interrupted_mid_chunk && local_stats.windows_processed < (chunk_hi - chunk_lo + 1ULL)) {
                // Do not mark a partially-finished chunk as done so resume re-scans it cleanly.
                break;
            }

            std::lock_guard<std::mutex> lock(ckpt_mutex);
            chunk_results[static_cast<std::size_t>(cid)] = ChunkResult{true, local_stats};
            while (contiguous_chunk < num_chunks &&
                   chunk_results[static_cast<std::size_t>(contiguous_chunk)].done) {
                committed_stats.add(chunk_results[static_cast<std::size_t>(contiguous_chunk)].stats);
                ++contiguous_chunk;
            }

            if (!cfg.checkpoint_path.empty() &&
                committed_stats.windows_processed - last_ckpt_windows >= cfg.checkpoint_interval) {
                std::uint64_t next_n = std::min(cfg.n_end + 1ULL, resume_n + contiguous_chunk * kChunkSize);
                double elapsed = prior_elapsed +
                    std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::string err;
                if (!erdos677::atomic_write_file(
                        cfg.checkpoint_path,
                        build_checkpoint_json(cfg, next_n, false, elapsed, committed_stats),
                        err)) {
                    std::lock_guard<std::mutex> io_lock(io_mutex);
                    std::cerr << "[WARN] Periodic checkpoint write failed: " << err << "\n";
                } else {
                    last_ckpt_windows = committed_stats.windows_processed;
                }
            }
        }
    };

    const std::uint32_t num_threads = static_cast<std::uint32_t>(
        std::min<std::uint64_t>(cfg.threads, num_chunks > 0 ? num_chunks : 1ULL));
    std::vector<std::thread> pool;
    pool.reserve(num_threads);
    for (std::uint32_t t = 0; t < num_threads; ++t) {
        pool.emplace_back(worker_fn);
    }
    for (auto& th : pool) {
        th.join();
    }

    const double total_elapsed = prior_elapsed +
        std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    const bool all_done = (contiguous_chunk == num_chunks);
    const std::uint64_t final_next_n = all_done
        ? (cfg.n_end + 1ULL)
        : (resume_n + contiguous_chunk * kChunkSize);

    if (!cfg.checkpoint_path.empty()) {
        std::string err;
        if (!erdos677::atomic_write_file(
                cfg.checkpoint_path,
                build_checkpoint_json(cfg, final_next_n, all_done, total_elapsed, committed_stats),
                err)) {
            std::cerr << "[ERROR] Final checkpoint write failed: " << err << "\n";
            return 1;
        }
    }

    if (!cfg.csv_out_path.empty() && all_done && !cfg.test_allow_overlap) {
        const std::int64_t n_cert = (cfg.n_start == 0)
            ? static_cast<std::int64_t>(cfg.n_end)
            : -1;
        if (!erdos677::append_frontier_csv_row(
                cfg.csv_out_path,
                "engine_b_stride",
                cfg.k,
                cfg.n_start,
                cfg.n_end,
                n_cert,
                committed_stats.windows_processed,
                committed_stats.pruned_lemma1,
                committed_stats.pruned_lemma3,
                committed_stats.surviving_lower_windows,
                committed_stats.upper_rejected_lemma2,
                committed_stats.candidates_checked,
                committed_stats.verified_collisions,
                total_elapsed,
                erdos677::get_max_rss_bytes(),
                cfg.checkpoint_path)) {
            std::cerr << "[WARN] Failed appending CSV row to " << cfg.csv_out_path << "\n";
        }
    }

    if (!cfg.quiet) {
        std::cout << "[engine_b] k=" << cfg.k
                  << " range=[" << cfg.n_start << "," << cfg.n_end << "]"
                  << " threads=" << num_threads
                  << " completed=" << (all_done ? "true" : "false")
                  << " processed=" << committed_stats.windows_processed
                  << " pruned_L1=" << committed_stats.pruned_lemma1
                  << " pruned_L3=" << committed_stats.pruned_lemma3
                  << " surviving=" << committed_stats.surviving_lower_windows
                  << " rej_L2=" << committed_stats.upper_rejected_lemma2
                  << " steps=" << committed_stats.stride_steps
                  << " crt_win=" << committed_stats.crt_windows
                  << " cand=" << committed_stats.candidates_checked
                  << " verified=" << committed_stats.verified_collisions
                  << " time=" << std::fixed << std::setprecision(3) << total_elapsed << "s\n";
    }

    if (g_signal_stop != 0 && !all_done) {
        return 130;
    }
    return 0;
}
