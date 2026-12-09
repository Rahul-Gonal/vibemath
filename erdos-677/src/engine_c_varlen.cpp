#include "sieve.hpp"

#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

namespace {

static constexpr std::uint64_t kP1 = 2305843009213693951ULL; // 2^61 - 1 (prime)
static constexpr std::uint64_t kP2 = 2305843009213693921ULL; // 2^61 - 31 (prime)

inline std::uint64_t mul_mod_p1(std::uint64_t a, std::uint64_t b) noexcept {
    const unsigned __int128 prod = static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    std::uint64_t res = static_cast<std::uint64_t>(prod & kP1) + static_cast<std::uint64_t>(prod >> 61);
    if (res >= kP1) {
        res -= kP1;
    }
    if (res >= kP1) {
        res -= kP1;
    }
    return res;
}

inline std::uint64_t mul_mod_p2(std::uint64_t a, std::uint64_t b) noexcept {
    return static_cast<std::uint64_t>(
        (static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b)) % kP2);
}

struct DivisorEntry {
    std::uint64_t d = 1;
    std::uint64_t d_p1 = 1;
    std::uint64_t d_p2 = 1;
    double log_d = 0.0;
};

// Precomputes the exact finite image of D(m, l) by evaluating one full period lcm(1..l-1).
std::vector<DivisorEntry> build_divisor_image(std::uint32_t l) {
    if (l <= 2) {
        return {DivisorEntry{1ULL, 1ULL, 1ULL, 0.0}};
    }
    std::uint64_t period = 1;
    for (std::uint32_t j = 1; j < l; ++j) {
        std::uint64_t g = erdos677::gcd_u64(period, j);
        period = (period / g) * j;
    }

    const erdos677::WindowModel model_l(l);
    const std::size_t sp = model_l.small_primes.size();
    std::vector<std::uint32_t> sum_v(sp, 0);
    std::vector<std::uint32_t> max_v(sp, 0);
    std::set<std::uint64_t> distinct_d;

    for (std::uint64_t m = 0; m < period; ++m) {
        std::fill(sum_v.begin(), sum_v.end(), 0);
        std::fill(max_v.begin(), max_v.end(), 0);
        for (std::uint32_t j = 1; j <= l; ++j) {
            std::uint64_t val = m + j;
            for (std::size_t si = 0; si < sp; ++si) {
                std::uint32_t p = model_l.small_primes[si];
                if (val % p == 0) {
                    std::uint32_t e = 0;
                    do {
                        val /= p;
                        ++e;
                    } while (val % p == 0);
                    sum_v[si] += e;
                    if (e > max_v[si]) {
                        max_v[si] = e;
                    }
                }
            }
        }
        std::uint64_t d = 1;
        for (std::size_t si = 0; si < sp; ++si) {
            std::uint32_t excess = sum_v[si] - max_v[si];
            for (std::uint32_t i = 0; i < excess; ++i) {
                d *= model_l.small_primes[si];
            }
        }
        distinct_d.insert(d);
    }

    std::vector<DivisorEntry> out;
    out.reserve(distinct_d.size());
    for (std::uint64_t d : distinct_d) {
        out.push_back(DivisorEntry{
            d,
            d % kP1,
            d % kP2,
            std::log(static_cast<double>(d)),
        });
    }
    return out;
}

// Two-stack O(1)-amortized sliding window queue for (mod P1, mod P2, log_sum) with zero modular inverses.
struct SlidingProdQueue {
    struct Node {
        std::uint64_t v1;
        std::uint64_t v2;
        double lv;
        std::uint64_t agg1;
        std::uint64_t agg2;
        double agg_log;
    };

    std::vector<Node> front;
    std::vector<Node> back;

    void clear() {
        front.clear();
        back.clear();
    }

    void push(std::uint64_t v1, std::uint64_t v2, double lv) {
        if (back.empty()) {
            back.push_back(Node{v1, v2, lv, v1, v2, lv});
        } else {
            const auto& top = back.back();
            back.push_back(Node{
                v1,
                v2,
                lv,
                mul_mod_p1(top.agg1, v1),
                mul_mod_p2(top.agg2, v2),
                top.agg_log + lv,
            });
        }
    }

    void pop() {
        if (front.empty()) {
            while (!back.empty()) {
                Node item = back.back();
                back.pop_back();
                if (front.empty()) {
                    item.agg1 = item.v1;
                    item.agg2 = item.v2;
                    item.agg_log = item.lv;
                } else {
                    const auto& top = front.back();
                    item.agg1 = mul_mod_p1(top.agg1, item.v1);
                    item.agg2 = mul_mod_p2(top.agg2, item.v2);
                    item.agg_log = top.agg_log + item.lv;
                }
                front.push_back(item);
            }
        }
        if (!front.empty()) {
            front.pop_back();
        }
    }

    void query(std::uint64_t& out1, std::uint64_t& out2, double& out_log) const noexcept {
        if (front.empty() && back.empty()) {
            out1 = 1;
            out2 = 1;
            out_log = 0.0;
        } else if (front.empty()) {
            out1 = back.back().agg1;
            out2 = back.back().agg2;
            out_log = back.back().agg_log;
        } else if (back.empty()) {
            out1 = front.back().agg1;
            out2 = front.back().agg2;
            out_log = front.back().agg_log;
        } else {
            out1 = mul_mod_p1(front.back().agg1, back.back().agg1);
            out2 = mul_mod_p2(front.back().agg2, back.back().agg2);
            out_log = front.back().agg_log + back.back().agg_log;
        }
    }
};

struct VarlenHit {
    std::uint64_t n = 0;
    std::uint32_t k = 0;
    std::uint64_t m = 0;
    std::uint32_t l = 0;
    std::string classification;
};

struct PairStats {
    std::uint32_t k = 0;
    std::uint32_t l = 0;
    std::uint64_t windows_checked = 0;
    std::uint64_t windows_within_ceiling = 0;
    std::uint64_t windows_above_ceiling = 0;
    std::uint64_t modular_hits = 0;
    std::uint64_t verified_hits = 0;
    std::uint64_t min_above_ceiling_n = std::numeric_limits<std::uint64_t>::max();
};

struct EngineCConfig {
    std::uint32_t k_min = 3;
    std::uint32_t k_max = 20;
    std::uint32_t l_min = 2;
    std::uint32_t l_max = 6;
    std::uint64_t n_start = 0;
    std::uint64_t n_max = 10000000;
    std::uint64_t m_ceiling = 1000000000000000ULL; // 10^15
    std::uint32_t threads = 0;
    std::string out_path = "results/varlen_hits.json";
    std::string verifier_path = "verifier/verify_varlen_677.py";
    bool quiet = false;
};

std::string classify_varlen_hit(std::uint64_t n, std::uint32_t k, std::uint64_t m, std::uint32_t l) {
    if ((n == 4 && k == 3 && m == 13 && l == 2) ||
        (n == 3 && k == 4 && m == 19 && l == 2) ||
        (n == 8 && k == 4 && m == 43 && l == 2) ||
        (n == 153 && k == 3 && m == 1363 && l == 2)) {
        return "KNOWN_SOLUTION";
    }
    if ((n == 2 && k == 5 && m == 19 && l == 2) ||
        (n == 1 && k == 6 && m == 19 && l == 2) ||
        (n == 0 && k == 7 && m == 19 && l == 2)) {
        return "KNOWN_PADDED_420";
    }
    return "NEW_DISCOVERY";
}

std::string build_varlen_json(
    const EngineCConfig& cfg,
    const std::vector<PairStats>& pair_stats,
    const std::vector<VarlenHit>& hits,
    double elapsed_sec) {
    std::ostringstream oss;
    oss << "{\n";
    oss << "  \"engine\": \"engine_c_varlen\",\n";
    oss << "  \"k_min\": " << cfg.k_min << ",\n";
    oss << "  \"k_max\": " << cfg.k_max << ",\n";
    oss << "  \"l_min\": " << cfg.l_min << ",\n";
    oss << "  \"l_max\": " << cfg.l_max << ",\n";
    oss << "  \"n_start\": " << cfg.n_start << ",\n";
    oss << "  \"n_max\": " << cfg.n_max << ",\n";
    oss << "  \"m_ceiling\": " << cfg.m_ceiling << ",\n";
    oss << "  \"precision_note\": \"Root bracketing uses double (53-bit significand) with +-2 bracket for est<=1e13 and +-8 bracket for 1e13<est<=1e15; windows above m_ceiling are skipped and tracked.\",\n";
    oss << "  \"elapsed_sec\": " << std::fixed << std::setprecision(6) << elapsed_sec << ",\n";
    oss << "  \"timestamp_utc\": \"" << erdos677::current_utc_iso8601() << "\",\n";
    oss << "  \"hits\": [\n";
    for (std::size_t i = 0; i < hits.size(); ++i) {
        const auto& h = hits[i];
        oss << "    {\n";
        oss << "      \"n\": " << h.n << ",\n";
        oss << "      \"k\": " << h.k << ",\n";
        oss << "      \"m\": " << h.m << ",\n";
        oss << "      \"l\": " << h.l << ",\n";
        oss << "      \"classification\": \"" << h.classification << "\"\n";
        oss << "    }" << (i + 1 < hits.size() ? "," : "") << "\n";
    }
    oss << "  ],\n";
    oss << "  \"pair_coverage\": [\n";
    for (std::size_t i = 0; i < pair_stats.size(); ++i) {
        const auto& ps = pair_stats[i];
        std::int64_t n_cert = -1;
        if (ps.min_above_ceiling_n == std::numeric_limits<std::uint64_t>::max()) {
            n_cert = static_cast<std::int64_t>(cfg.n_max);
        } else if (ps.min_above_ceiling_n > cfg.n_start) {
            n_cert = static_cast<std::int64_t>(ps.min_above_ceiling_n - 1ULL);
        }
        oss << "    {\n";
        oss << "      \"k\": " << ps.k << ",\n";
        oss << "      \"l\": " << ps.l << ",\n";
        oss << "      \"windows_checked\": " << ps.windows_checked << ",\n";
        oss << "      \"windows_within_ceiling\": " << ps.windows_within_ceiling << ",\n";
        oss << "      \"windows_above_ceiling\": " << ps.windows_above_ceiling << ",\n";
        oss << "      \"n_certified_exact_within_m_ceiling\": " << n_cert << ",\n";
        oss << "      \"modular_hits\": " << ps.modular_hits << ",\n";
        oss << "      \"verified_hits\": " << ps.verified_hits << "\n";
        oss << "    }" << (i + 1 < pair_stats.size() ? "," : "") << "\n";
    }
    oss << "  ]\n";
    oss << "}\n";
    return oss.str();
}

void process_chunk_k(
    std::uint64_t chunk_lo,
    std::uint64_t chunk_hi,
    std::uint32_t k,
    const EngineCConfig& cfg,
    const erdos677::WindowModel& model_k,
    const std::vector<std::vector<DivisorEntry>>& div_images,
    const std::vector<std::uint32_t>& base_primes,
    erdos677::SegmentedFactorBuffer& buf,
    std::vector<std::uint64_t>& x_ge_k_p1,
    std::vector<std::uint64_t>& x_ge_k_p2,
    std::vector<double>& log_ge_k,
    std::mutex& io_mutex,
    std::vector<PairStats>& local_pair_stats,
    std::vector<VarlenHit>& local_hits) {
    const std::uint32_t l_hi = std::min<std::uint32_t>(cfg.l_max, k - 1U);
    if (l_hi < cfg.l_min) {
        return;
    }

    buf.factor_range(chunk_lo + 1ULL, chunk_hi + k + 2ULL, base_primes);
    const std::size_t elem_len = buf.len;
    x_ge_k_p1.resize(elem_len);
    x_ge_k_p2.resize(elem_len);
    log_ge_k.resize(elem_len);

    for (std::size_t idx = 0; idx < elem_len; ++idx) {
        std::uint64_t x_large = 1;
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            if (p >= k) {
                for (std::uint32_t i = 0; i < e; ++i) {
                    x_large *= p;
                }
            }
        });
        x_ge_k_p1[idx] = x_large % kP1;
        x_ge_k_p2[idx] = x_large % kP2;
        log_ge_k[idx] = (x_large > 1ULL) ? std::log(static_cast<double>(x_large)) : 0.0;
    }

    const std::size_t sp_count = model_k.small_primes.size();
    std::vector<std::array<std::uint16_t, 64>> freq(sp_count);
    std::vector<std::uint8_t> max_e(sp_count, 0);
    for (std::size_t i = 0; i < sp_count; ++i) {
        freq[i].fill(0);
    }

    SlidingProdQueue q_large;
    std::uint64_t small_p1 = 1;
    std::uint64_t small_p2 = 1;
    double log_small = 0.0;
    bool small_dirty = true;

    auto add_elem = [&](std::size_t idx) {
        q_large.push(x_ge_k_p1[idx], x_ge_k_p2[idx], log_ge_k[idx]);
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            std::int32_t sidx = model_k.index_of_small_prime(p);
            if (sidx >= 0) {
                std::size_t si = static_cast<std::size_t>(sidx);
                ++freq[si][e];
                if (e > max_e[si]) {
                    max_e[si] = static_cast<std::uint8_t>(e);
                    small_dirty = true;
                }
            }
        });
    };

    auto remove_elem = [&](std::size_t idx) {
        q_large.pop();
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            std::int32_t sidx = model_k.index_of_small_prime(p);
            if (sidx >= 0) {
                std::size_t si = static_cast<std::size_t>(sidx);
                --freq[si][e];
                if (e == max_e[si] && freq[si][e] == 0) {
                    std::uint8_t ne = static_cast<std::uint8_t>(e - 1);
                    while (ne > 0 && freq[si][ne] == 0) {
                        --ne;
                    }
                    max_e[si] = ne;
                    small_dirty = true;
                }
            }
        });
    };

    for (std::uint32_t j = 0; j < k; ++j) {
        add_elem(j);
    }

    const double ceil_guard = static_cast<double>(cfg.m_ceiling) + 16.0;
    const double log_ceil_guard = std::log(ceil_guard + static_cast<double>(cfg.l_max) + 16.0);

    for (std::uint64_t n = chunk_lo; n <= chunk_hi; ++n) {
        const std::size_t n_idx = static_cast<std::size_t>(n - chunk_lo);
        if (small_dirty) {
            small_p1 = 1;
            small_p2 = 1;
            log_small = 0.0;
            for (std::size_t si = 0; si < sp_count; ++si) {
                std::uint8_t me = max_e[si];
                if (me > 0) {
                    std::uint64_t p = model_k.small_primes[si];
                    std::uint64_t q = 1;
                    for (std::uint8_t i = 0; i < me; ++i) {
                        q *= p;
                    }
                    small_p1 = mul_mod_p1(small_p1, q % kP1);
                    small_p2 = mul_mod_p2(small_p2, q % kP2);
                    log_small += static_cast<double>(me) * model_k.log_p[si];
                }
            }
            small_dirty = false;
        }

        std::uint64_t large_p1 = 1;
        std::uint64_t large_p2 = 1;
        double log_large = 0.0;
        q_large.query(large_p1, large_p2, log_large);

        const std::uint64_t M_p1 = mul_mod_p1(small_p1, large_p1);
        const std::uint64_t M_p2 = mul_mod_p2(small_p2, large_p2);
        const double log_M = log_small + log_large;

        for (std::uint32_t l = cfg.l_min; l <= l_hi; ++l) {
            PairStats& ps = local_pair_stats[l - cfg.l_min];
            ++ps.windows_checked;
            bool any_within = false;
            bool any_above = false;

            const auto& divs = div_images[l];
            for (const auto& div : divs) {
                const double arg = (div.log_d + log_M) / static_cast<double>(l);
                if (!std::isfinite(arg) || arg > log_ceil_guard) {
                    any_above = true;
                    continue;
                }
                const double est = std::exp(arg) - 0.5 * static_cast<double>(l + 1U);
                if (est > ceil_guard) {
                    any_above = true;
                    continue;
                }
                any_within = true;
                if (est + 10.0 < static_cast<double>(n + k)) {
                    continue;
                }

                const std::int64_t margin = (est > 1.0e13) ? 8 : 2;
                const std::int64_t m0 = static_cast<std::int64_t>(std::floor(est));
                const std::int64_t lo_s = std::max<std::int64_t>(
                    static_cast<std::int64_t>(n + k), m0 - margin);
                const std::int64_t hi_s = m0 + margin;
                if (lo_s > hi_s) {
                    continue;
                }
                const std::uint64_t m_lo = static_cast<std::uint64_t>(lo_s);
                const std::uint64_t m_hi = std::min<std::uint64_t>(
                    cfg.m_ceiling, static_cast<std::uint64_t>(hi_s));

                const std::uint64_t target_p1 = mul_mod_p1(div.d_p1, M_p1);
                const std::uint64_t target_p2 = mul_mod_p2(div.d_p2, M_p2);

                for (std::uint64_t m = m_lo; m <= m_hi; ++m) {
                    std::uint64_t prod1 = 1;
                    for (std::uint32_t j = 1; j <= l; ++j) {
                        prod1 = mul_mod_p1(prod1, (m + j) % kP1);
                    }
                    if (prod1 != target_p1) {
                        continue;
                    }
                    std::uint64_t prod2 = 1;
                    for (std::uint32_t j = 1; j <= l; ++j) {
                        prod2 = mul_mod_p2(prod2, (m + j) % kP2);
                    }
                    if (prod2 != target_p2) {
                        continue;
                    }

                    ++ps.modular_hits;
                    auto vec_n = erdos677::window_valuation_vector(n, k, base_primes);
                    auto vec_m = erdos677::window_valuation_vector(m, l, base_primes);
                    if (!erdos677::valuation_vectors_equal(vec_n, vec_m)) {
                        continue;
                    }

                    std::lock_guard<std::mutex> lock(io_mutex);
                    if (!erdos677::invoke_varlen_verifier(cfg.verifier_path, n, k, m, l)) {
                        std::cerr << "[FATAL] verify_varlen_677.py rejected ("
                                  << n << ", " << k << ", " << m << ", " << l << ")\n";
                        std::exit(2);
                    }
                    ++ps.verified_hits;
                    std::string cls = classify_varlen_hit(n, k, m, l);
                    local_hits.push_back(VarlenHit{n, k, m, l, cls});
                    if (!cfg.quiet) {
                        std::cout << "[CONFIRMED VARLEN HIT] n=" << n
                                  << " k=" << k << " m=" << m << " l=" << l
                                  << " [" << cls << "]\n";
                    }
                }
            }

            if (any_within) {
                ++ps.windows_within_ceiling;
            }
            if (any_above) {
                ++ps.windows_above_ceiling;
                if (n < ps.min_above_ceiling_n) {
                    ps.min_above_ceiling_n = n;
                }
            }
        }

        if (n < chunk_hi) {
            remove_elem(n_idx);
            add_elem(n_idx + k);
        }
    }
}

void print_usage(const char* prog) {
    std::cerr << "Usage: " << prog
              << " [--k-min 3] [--k-max 20] [--l-min 2] [--l-max 6]"
              << " [--n-start 0] [--n-max 10000000] [--m-ceiling 1000000000000000]"
              << " [--threads 8] [--out results/varlen_hits.json]"
              << " [--verifier verifier/verify_varlen_677.py] [--quiet]\n";
}

bool parse_args(int argc, char** argv, EngineCConfig& cfg) {
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const char* name) -> const char* {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << name << "\n";
                return nullptr;
            }
            return argv[++i];
        };
        if (arg == "--k-min") {
            const char* v = need_val("--k-min");
            if (!v) return false;
            cfg.k_min = static_cast<std::uint32_t>(std::stoul(v));
        } else if (arg == "--k-max") {
            const char* v = need_val("--k-max");
            if (!v) return false;
            cfg.k_max = static_cast<std::uint32_t>(std::stoul(v));
        } else if (arg == "--l-min") {
            const char* v = need_val("--l-min");
            if (!v) return false;
            cfg.l_min = static_cast<std::uint32_t>(std::stoul(v));
        } else if (arg == "--l-max") {
            const char* v = need_val("--l-max");
            if (!v) return false;
            cfg.l_max = static_cast<std::uint32_t>(std::stoul(v));
        } else if (arg == "--n-start") {
            const char* v = need_val("--n-start");
            if (!v) return false;
            cfg.n_start = std::stoull(v);
        } else if (arg == "--n-max") {
            const char* v = need_val("--n-max");
            if (!v) return false;
            cfg.n_max = std::stoull(v);
        } else if (arg == "--m-ceiling") {
            const char* v = need_val("--m-ceiling");
            if (!v) return false;
            cfg.m_ceiling = std::stoull(v);
        } else if (arg == "--threads") {
            const char* v = need_val("--threads");
            if (!v) return false;
            cfg.threads = static_cast<std::uint32_t>(std::stoul(v));
        } else if (arg == "--out") {
            const char* v = need_val("--out");
            if (!v) return false;
            cfg.out_path = v;
        } else if (arg == "--verifier") {
            const char* v = need_val("--verifier");
            if (!v) return false;
            cfg.verifier_path = v;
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
    if (cfg.l_min < 2 || cfg.l_max < cfg.l_min || cfg.l_max > 15) {
        std::cerr << "Invalid l range (require 2 <= l_min <= l_max <= 15)\n";
        return false;
    }
    if (cfg.k_min < 3 || cfg.k_max < cfg.k_min || cfg.n_max < cfg.n_start) {
        std::cerr << "Invalid k or n range\n";
        return false;
    }
    if (cfg.threads == 0) {
        unsigned int hw = std::thread::hardware_concurrency();
        cfg.threads = hw > 0 ? hw : 4;
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    EngineCConfig cfg;
    if (!parse_args(argc, argv, cfg)) {
        return 1;
    }

    const auto t0 = std::chrono::steady_clock::now();

    std::vector<std::vector<DivisorEntry>> div_images(cfg.l_max + 1);
    for (std::uint32_t l = cfg.l_min; l <= cfg.l_max; ++l) {
        div_images[l] = build_divisor_image(l);
    }

    const std::uint64_t prime_limit = std::max<std::uint64_t>(
        100000ULL, erdos677::isqrt_u64(cfg.n_max + cfg.k_max + 16ULL) + 100ULL);
    const std::vector<std::uint32_t> base_primes = erdos677::sieve_primes(prime_limit);

    std::vector<PairStats> all_pair_stats;
    std::vector<VarlenHit> all_hits;
    std::mutex io_mutex;

    static constexpr std::uint64_t kChunkSize = 32768;
    const std::uint64_t total_windows = cfg.n_max - cfg.n_start + 1ULL;
    const std::uint64_t num_chunks = (total_windows + kChunkSize - 1ULL) / kChunkSize;

    for (std::uint32_t k = cfg.k_min; k <= cfg.k_max; ++k) {
        const std::uint32_t l_hi = std::min<std::uint32_t>(cfg.l_max, k - 1U);
        if (l_hi < cfg.l_min) {
            continue;
        }
        const std::uint32_t num_l = l_hi - cfg.l_min + 1U;
        const erdos677::WindowModel model_k(k);

        std::vector<PairStats> k_pair_stats(num_l);
        for (std::uint32_t li = 0; li < num_l; ++li) {
            k_pair_stats[li].k = k;
            k_pair_stats[li].l = cfg.l_min + li;
        }

        std::atomic<std::uint64_t> next_chunk{0};
        const std::uint32_t n_threads = static_cast<std::uint32_t>(
            std::min<std::uint64_t>(cfg.threads, num_chunks > 0 ? num_chunks : 1ULL));

        std::vector<std::vector<PairStats>> thread_pair_stats(n_threads, k_pair_stats);
        std::vector<std::vector<VarlenHit>> thread_hits(n_threads);
        std::vector<std::thread> pool;
        pool.reserve(n_threads);

        for (std::uint32_t tid = 0; tid < n_threads; ++tid) {
            pool.emplace_back([&, tid]() {
                erdos677::SegmentedFactorBuffer buf;
                buf.resize(kChunkSize + k + 2ULL);
                std::vector<std::uint64_t> x_ge_k_p1;
                std::vector<std::uint64_t> x_ge_k_p2;
                std::vector<double> log_ge_k;

                while (true) {
                    std::uint64_t cid = next_chunk.fetch_add(1ULL, std::memory_order_relaxed);
                    if (cid >= num_chunks) {
                        break;
                    }
                    std::uint64_t chunk_lo = cfg.n_start + cid * kChunkSize;
                    std::uint64_t chunk_hi = std::min(cfg.n_max, chunk_lo + kChunkSize - 1ULL);
                    process_chunk_k(
                        chunk_lo,
                        chunk_hi,
                        k,
                        cfg,
                        model_k,
                        div_images,
                        base_primes,
                        buf,
                        x_ge_k_p1,
                        x_ge_k_p2,
                        log_ge_k,
                        io_mutex,
                        thread_pair_stats[tid],
                        thread_hits[tid]);
                }
            });
        }
        for (auto& th : pool) {
            th.join();
        }

        for (std::uint32_t tid = 0; tid < n_threads; ++tid) {
            for (std::uint32_t li = 0; li < num_l; ++li) {
                const auto& src = thread_pair_stats[tid][li];
                auto& dst = k_pair_stats[li];
                dst.windows_checked += src.windows_checked;
                dst.windows_within_ceiling += src.windows_within_ceiling;
                dst.windows_above_ceiling += src.windows_above_ceiling;
                dst.modular_hits += src.modular_hits;
                dst.verified_hits += src.verified_hits;
                if (src.min_above_ceiling_n < dst.min_above_ceiling_n) {
                    dst.min_above_ceiling_n = src.min_above_ceiling_n;
                }
            }
            all_hits.insert(all_hits.end(), thread_hits[tid].begin(), thread_hits[tid].end());
        }

        for (const auto& ps : k_pair_stats) {
            all_pair_stats.push_back(ps);
            if (!cfg.quiet) {
                std::int64_t n_cert = -1;
                if (ps.min_above_ceiling_n == std::numeric_limits<std::uint64_t>::max()) {
                    n_cert = static_cast<std::int64_t>(cfg.n_max);
                } else if (ps.min_above_ceiling_n > cfg.n_start) {
                    n_cert = static_cast<std::int64_t>(ps.min_above_ceiling_n - 1ULL);
                }
                std::cout << "[engine_c] k=" << ps.k << " l=" << ps.l
                          << " checked=" << ps.windows_checked
                          << " within_ceil=" << ps.windows_within_ceiling
                          << " above_ceil=" << ps.windows_above_ceiling
                          << " n_cert_exact=" << n_cert
                          << " mod_hits=" << ps.modular_hits
                          << " verified=" << ps.verified_hits << "\n";
            }
        }
    }

    std::sort(all_hits.begin(), all_hits.end(), [](const VarlenHit& a, const VarlenHit& b) {
        if (a.k != b.k) return a.k < b.k;
        if (a.l != b.l) return a.l < b.l;
        if (a.n != b.n) return a.n < b.n;
        return a.m < b.m;
    });

    const double elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!cfg.out_path.empty()) {
        std::string err;
        if (!erdos677::atomic_write_file(
                cfg.out_path,
                build_varlen_json(cfg, all_pair_stats, all_hits, elapsed_sec),
                err)) {
            std::cerr << "[ERROR] Failed writing " << cfg.out_path << ": " << err << "\n";
            return 1;
        }
    }

    if (!cfg.quiet) {
        std::cout << "[engine_c] done: total_hits=" << all_hits.size()
                  << " elapsed=" << std::fixed << std::setprecision(3) << elapsed_sec << "s\n";
    }
    return 0;
}
