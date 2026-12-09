#include "sieve.hpp"

#include <cinttypes>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <queue>
#include <sstream>
#include <string>
#include <vector>

namespace {

struct HashSlot {
    static constexpr std::uint64_t kEmpty = std::numeric_limits<std::uint64_t>::max();
    std::uint64_t h1 = 0;
    std::uint64_t h2 = 0;
    std::uint64_t n = kEmpty;
    std::uint64_t m_max = 0;
};

class ZobristTable {
public:
    explicit ZobristTable(std::size_t initial_pow2 = 1024) {
        std::size_t cap = 1024;
        while (cap < initial_pow2) {
            cap <<= 1;
        }
        slots_.assign(cap, HashSlot{});
        mask_ = cap - 1;
    }

    std::size_t size() const noexcept { return count_; }
    std::size_t capacity() const noexcept { return slots_.size(); }

    void insert(std::uint64_t h1, std::uint64_t h2, std::uint64_t n, std::uint64_t m_max) {
        if ((count_ + 1) * 10 >= slots_.size() * 7) {
            rehash(slots_.size() * 2);
        }
        std::size_t idx = static_cast<std::size_t>(erdos677::mix_hash128(h1, h2)) & mask_;
        while (slots_[idx].n != HashSlot::kEmpty) {
            idx = (idx + 1) & mask_;
        }
        slots_[idx] = HashSlot{h1, h2, n, m_max};
        ++count_;
    }

    template <typename Callback>
    void for_each_match(std::uint64_t h1, std::uint64_t h2, Callback&& cb) const {
        std::size_t idx = static_cast<std::size_t>(erdos677::mix_hash128(h1, h2)) & mask_;
        while (slots_[idx].n != HashSlot::kEmpty) {
            if (slots_[idx].h1 == h1 && slots_[idx].h2 == h2) {
                cb(slots_[idx]);
            }
            idx = (idx + 1) & mask_;
        }
    }

    bool erase(std::uint64_t h1, std::uint64_t h2, std::uint64_t n) {
        std::size_t i = static_cast<std::size_t>(erdos677::mix_hash128(h1, h2)) & mask_;
        while (slots_[i].n != HashSlot::kEmpty) {
            if (slots_[i].n == n && slots_[i].h1 == h1 && slots_[i].h2 == h2) {
                backshift_delete(i);
                --count_;
                return true;
            }
            i = (i + 1) & mask_;
        }
        return false;
    }

private:
    std::vector<HashSlot> slots_;
    std::size_t mask_ = 0;
    std::size_t count_ = 0;

    void backshift_delete(std::size_t i) {
        std::size_t j = i;
        while (true) {
            j = (j + 1) & mask_;
            if (slots_[j].n == HashSlot::kEmpty) {
                slots_[i].n = HashSlot::kEmpty;
                return;
            }
            std::size_t home =
                static_cast<std::size_t>(erdos677::mix_hash128(slots_[j].h1, slots_[j].h2)) & mask_;
            bool stay = (i < j) ? (home > i && home <= j) : (home > i || home <= j);
            if (!stay) {
                slots_[i] = slots_[j];
                i = j;
            }
        }
    }

    void rehash(std::size_t new_cap) {
        std::vector<HashSlot> old = std::move(slots_);
        slots_.assign(new_cap, HashSlot{});
        mask_ = new_cap - 1;
        count_ = 0;
        for (const auto& s : old) {
            if (s.n != HashSlot::kEmpty) {
                insert(s.h1, s.h2, s.n, s.m_max);
            }
        }
    }
};

struct ExpiryItem {
    std::uint64_t m_max;
    std::uint64_t n;
    std::uint64_t h1;
    std::uint64_t h2;

    bool operator>(const ExpiryItem& other) const noexcept {
        if (m_max != other.m_max) {
            return m_max > other.m_max;
        }
        return n > other.n;
    }
};

struct KStats {
    std::uint32_t k = 0;
    std::uint64_t n_max = 0;
    std::uint64_t windows_checked = 0;
    std::uint64_t pruned_lemma1 = 0;
    std::uint64_t pruned_lemma3 = 0;
    std::uint64_t surviving_lower_windows = 0;
    std::uint64_t upper_rejected_lemma2 = 0;
    std::uint64_t hash_hits = 0;
    std::uint64_t verified_collisions = 0;
    std::int64_t n_certified_unbounded_m = -1;
    std::int64_t n_max_evicted = -1;
    std::size_t max_active_table_size = 0;
    double elapsed_sec = 0.0;
};

struct EngineAConfig {
    std::uint32_t k_min = 5;
    std::uint32_t k_max = 40;
    std::uint64_t n_max = 10000000;
    bool k_min_set = false;
    bool k_max_set = false;
    bool n_max_set = false;
    std::string checkpoint_path;
    std::string csv_out_path;
    std::string counterexample_out = "results/COUNTEREXAMPLE_FOUND.json";
    bool custom_ce_out = false;
    std::string verifier_path = "verifier/verify_677.py";
    std::string varlen_verifier_path = "verifier/verify_varlen_677.py";
    bool test_allow_overlap = false;
    bool shared_k_control = false;
    std::size_t seg_size = 262144;
    bool quiet = false;
};

std::string build_checkpoint_json(const EngineAConfig& cfg, const std::vector<KStats>& results) {
    std::ostringstream oss;
    oss << "{\n";
    oss << "  \"engine\": \"engine_a_zobrist\",\n";
    oss << "  \"k_min\": " << cfg.k_min << ",\n";
    oss << "  \"k_max\": " << cfg.k_max << ",\n";
    oss << "  \"n_max\": " << cfg.n_max << ",\n";
    oss << "  \"test_allow_overlap\": " << (cfg.test_allow_overlap ? "true" : "false") << ",\n";
    oss << "  \"timestamp_utc\": \"" << erdos677::current_utc_iso8601() << "\",\n";
    oss << "  \"results\": [\n";
    for (std::size_t i = 0; i < results.size(); ++i) {
        const auto& r = results[i];
        oss << "    {\n";
        oss << "      \"k\": " << r.k << ",\n";
        oss << "      \"n_max\": " << r.n_max << ",\n";
        oss << "      \"windows_checked\": " << r.windows_checked << ",\n";
        oss << "      \"pruned_lemma1\": " << r.pruned_lemma1 << ",\n";
        oss << "      \"pruned_lemma3\": " << r.pruned_lemma3 << ",\n";
        oss << "      \"surviving_lower_windows\": " << r.surviving_lower_windows << ",\n";
        oss << "      \"upper_rejected_lemma2\": " << r.upper_rejected_lemma2 << ",\n";
        oss << "      \"hash_hits\": " << r.hash_hits << ",\n";
        oss << "      \"verified_collisions\": " << r.verified_collisions << ",\n";
        oss << "      \"n_certified_unbounded_m\": " << r.n_certified_unbounded_m << ",\n";
        oss << "      \"n_max_evicted\": " << r.n_max_evicted << ",\n";
        oss << "      \"max_active_table_size\": " << r.max_active_table_size << ",\n";
        oss << "      \"elapsed_sec\": " << std::fixed << std::setprecision(6) << r.elapsed_sec << "\n";
        oss << "    }" << (i + 1 < results.size() ? "," : "") << "\n";
    }
    oss << "  ]\n";
    oss << "}\n";
    return oss.str();
}

KStats run_for_k(
    std::uint32_t k,
    const EngineAConfig& cfg,
    const std::vector<std::uint32_t>& base_primes,
    bool& found_real_counterexample) {
    const auto t0 = std::chrono::steady_clock::now();
    KStats stats;
    stats.k = k;
    stats.n_max = cfg.n_max;

    const erdos677::WindowModel model(k);
    const std::size_t sp_count = model.small_primes.size();

    std::vector<std::uint32_t> sum_v(sp_count, 0);
    std::vector<std::uint8_t> max_e(sp_count, 0);
    std::vector<std::array<std::uint16_t, 64>> freq(sp_count);
    std::vector<std::array<std::uint64_t, 64>> last_x(sp_count);
    for (std::size_t i = 0; i < sp_count; ++i) {
        freq[i].fill(0);
        last_x[i].fill(0);
    }
    // Precompute smallest exponent e such that p^e >= k for each p <= k - 1.
    std::vector<std::uint8_t> min_exp_ge_k(sp_count, 0);
    for (std::size_t i = 0; i < sp_count; ++i) {
        std::uint64_t p = model.small_primes[i];
        std::uint64_t q = p;
        std::uint8_t e = 1;
        while (q < k) {
            q *= p;
            ++e;
        }
        min_exp_ge_k[i] = e;
    }

    erdos677::Hash128 current_hash{0, 0};
    std::uint32_t pp_count = 0;
    std::deque<std::pair<std::uint64_t, std::uint64_t>> reach_deque;

    erdos677::SegmentedFactorBuffer buf;
    buf.resize(cfg.seg_size + k + 2);

    ZobristTable table(65536);
    std::priority_queue<ExpiryItem, std::vector<ExpiryItem>, std::greater<ExpiryItem>> min_heap;

    auto add_element = [&](std::size_t idx, std::uint64_t x) {
        if (buf.is_prime_power(idx)) {
            ++pp_count;
        }
        std::uint64_t max_q_ge_k = 0;
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            std::int32_t sidx = model.index_of_small_prime(p);
            if (sidx >= 0) {
                std::size_t si = static_cast<std::size_t>(sidx);
                sum_v[si] += e;
                ++freq[si][e];
                last_x[si][e] = x;
                if (e > max_e[si]) {
                    if (max_e[si] > 0) {
                        current_hash ^= erdos677::zobrist_pp(p, max_e[si]);
                    }
                    max_e[si] = static_cast<std::uint8_t>(e);
                    current_hash ^= erdos677::zobrist_pp(p, max_e[si]);
                }
            } else {
                current_hash ^= erdos677::zobrist_pp(p, e);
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
        if (buf.is_prime_power(idx)) {
            --pp_count;
        }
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
                    current_hash ^= erdos677::zobrist_pp(p, max_e[si]);
                    std::uint8_t ne = static_cast<std::uint8_t>(e - 1);
                    while (ne > 0 && freq[si][ne] == 0) {
                        --ne;
                    }
                    max_e[si] = ne;
                    if (ne > 0) {
                        current_hash ^= erdos677::zobrist_pp(p, ne);
                    }
                }
            } else {
                current_hash ^= erdos677::zobrist_pp(p, e);
            }
        });
    };

    const std::uint64_t total_windows = cfg.n_max + 1ULL;
    bool initialized_window = false;
    bool abort_loop = false;

    for (std::uint64_t seg_w_start = 0; seg_w_start < total_windows && !abort_loop; seg_w_start += cfg.seg_size) {
        std::uint64_t seg_w_end = std::min(total_windows, seg_w_start + cfg.seg_size);
        std::uint64_t elem_lo = seg_w_start + 1;
        // Include +1 extra element for sliding the final w in [seg_w_start, seg_w_end - 1].
        std::uint64_t elem_hi = seg_w_end + k + 1;
        buf.factor_range(elem_lo, elem_hi, base_primes);

        if (!initialized_window) {
            for (std::uint32_t j = 0; j < k; ++j) {
                add_element(j, 1ULL + j);
            }
            initialized_window = true;
        }

        for (std::uint64_t w = seg_w_start; w < seg_w_end; ++w) {
            ++stats.windows_checked;
            const std::size_t w_idx = static_cast<std::size_t>(w - seg_w_start);

            // 1. Evict lower windows whose m_max < w.
            while (!min_heap.empty() && min_heap.top().m_max < w) {
                ExpiryItem top = min_heap.top();
                min_heap.pop();
                table.erase(top.h1, top.h2, top.n);
                if (static_cast<std::int64_t>(top.n) > stats.n_max_evicted) {
                    stats.n_max_evicted = static_cast<std::int64_t>(top.n);
                }
            }

            // 2. Evaluate w as upper window m.
            if (cfg.test_allow_overlap || pp_count == 0) {
                table.for_each_match(current_hash.h1, current_hash.h2, [&](const HashSlot& slot) {
                    const bool domain_ok = cfg.test_allow_overlap
                        ? (w > slot.n)
                        : (w >= slot.n + k);
                    if (!domain_ok || w > slot.m_max) {
                        return;
                    }
                    ++stats.hash_hits;

                    // Lemma 4: Exact sorted (prime, max_exponent) comparison before external verification.
                    auto vec_n = erdos677::window_valuation_vector(slot.n, k, base_primes);
                    auto vec_m = erdos677::window_valuation_vector(w, k, base_primes);
                    if (!erdos677::valuation_vectors_equal(vec_n, vec_m)) {
                        return;
                    }

                    bool verified = erdos677::invoke_python_verifier(
                        cfg.verifier_path,
                        slot.n,
                        w,
                        k,
                        cfg.test_allow_overlap,
                        cfg.test_allow_overlap);
                    if (!verified) {
                        std::cerr << "[FATAL] Python verifier rejected exact vector match ("
                                  << slot.n << ", " << w << ", " << k << ")\n";
                        std::exit(2);
                    }
                    ++stats.verified_collisions;

                    if (!cfg.test_allow_overlap || cfg.custom_ce_out) {
                        std::string err;
                        if (!erdos677::write_counterexample_json(
                                cfg.counterexample_out,
                                slot.n,
                                w,
                                k,
                                "engine_a_zobrist",
                                cfg.verifier_path,
                                cfg.test_allow_overlap,
                                err)) {
                            std::cerr << "[ERROR] Failed writing counterexample JSON: " << err << "\n";
                            std::exit(2);
                        }
                    }

                    std::cout << "[CONFIRMED COUNTEREXAMPLE] n=" << slot.n
                              << " m=" << w << " k=" << k << "\n";
                    if (!cfg.test_allow_overlap) {
                        found_real_counterexample = true;
                        abort_loop = true;
                    }
                });
                if (abort_loop) {
                    break;
                }
            } else {
                ++stats.upper_rejected_lemma2;
            }

            // 3. Evaluate w as lower window n.
            double sum_ln = 0.0;
            for (std::uint32_t j = 0; j < k; ++j) {
                sum_ln += buf.logs[w_idx + j];
            }
            bool d_eq_fact = false;
            std::uint64_t m_max = erdos677::compute_m_max(model, sum_v, max_e, sum_ln, d_eq_fact);
            bool survived = true;
            if (d_eq_fact) {
                ++stats.pruned_lemma1;
                survived = false;
            } else if ((!cfg.test_allow_overlap && m_max < w + k) ||
                       (cfg.test_allow_overlap && m_max <= w)) {
                ++stats.pruned_lemma1;
                survived = false;
            } else if (!cfg.test_allow_overlap) {
                std::uint64_t max_reach = reach_deque.empty() ? 0ULL : reach_deque.front().second;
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
                    ++stats.pruned_lemma3;
                    survived = false;
                }
            }

            if (survived) {
                ++stats.surviving_lower_windows;
                table.insert(current_hash.h1, current_hash.h2, w, m_max);
                min_heap.push(ExpiryItem{m_max, w, current_hash.h1, current_hash.h2});
                if (table.size() > stats.max_active_table_size) {
                    stats.max_active_table_size = table.size();
                }
            }

            // 4. Slide window w -> w + 1.
            if (w < cfg.n_max) {
                remove_element(w_idx, w + 1);
                add_element(w_idx + k, w + k + 1);
            }
        }
    }

    // Final eviction of entries with m_max <= n_max (they were already checked against all m <= m_max).
    while (!min_heap.empty() && min_heap.top().m_max <= cfg.n_max) {
        ExpiryItem top = min_heap.top();
        min_heap.pop();
        table.erase(top.h1, top.h2, top.n);
        if (static_cast<std::int64_t>(top.n) > stats.n_max_evicted) {
            stats.n_max_evicted = static_cast<std::int64_t>(top.n);
        }
    }

    if (!abort_loop) {
        if (min_heap.empty()) {
            stats.n_certified_unbounded_m = static_cast<std::int64_t>(cfg.n_max);
        } else {
            std::uint64_t min_unexpired_n = std::numeric_limits<std::uint64_t>::max();
            while (!min_heap.empty()) {
                if (min_heap.top().n < min_unexpired_n) {
                    min_unexpired_n = min_heap.top().n;
                }
                min_heap.pop();
            }
            stats.n_certified_unbounded_m = (min_unexpired_n == 0)
                ? -1
                : static_cast<std::int64_t>(min_unexpired_n - 1);
        }
    }

    const auto t1 = std::chrono::steady_clock::now();
    stats.elapsed_sec = std::chrono::duration<double>(t1 - t0).count();
    return stats;
}

int run_shared_k_control(
    const EngineAConfig& cfg,
    const std::vector<std::uint32_t>& base_primes) {
    const auto t0 = std::chrono::steady_clock::now();
    const std::uint32_t num_k = cfg.k_max - cfg.k_min + 1;

    struct KState {
        std::uint32_t k = 0;
        erdos677::WindowModel model;
        std::vector<std::array<std::uint16_t, 64>> freq;
        std::vector<std::uint8_t> max_e;
        erdos677::Hash128 current_hash{0, 0};
        std::uint32_t pp_count = 0;

        explicit KState(std::uint32_t width)
            : k(width),
              model(width),
              freq(model.small_primes.size()),
              max_e(model.small_primes.size(), 0) {
            for (auto& arr : freq) {
                arr.fill(0);
            }
        }
    };

    std::vector<KState> states;
    states.reserve(num_k);
    for (std::uint32_t k = cfg.k_min; k <= cfg.k_max; ++k) {
        states.emplace_back(k);
    }

    erdos677::SegmentedFactorBuffer buf;
    buf.resize(cfg.seg_size + cfg.k_max + 2);
    ZobristTable shared_table(32768);

    auto add_elem = [&](KState& st, std::size_t idx) {
        if (buf.is_prime_power(idx)) {
            ++st.pp_count;
        }
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            std::int32_t sidx = st.model.index_of_small_prime(p);
            if (sidx >= 0) {
                std::size_t si = static_cast<std::size_t>(sidx);
                ++st.freq[si][e];
                if (e > st.max_e[si]) {
                    if (st.max_e[si] > 0) {
                        st.current_hash ^= erdos677::zobrist_pp(p, st.max_e[si]);
                    }
                    st.max_e[si] = static_cast<std::uint8_t>(e);
                    st.current_hash ^= erdos677::zobrist_pp(p, st.max_e[si]);
                }
            } else {
                st.current_hash ^= erdos677::zobrist_pp(p, e);
            }
        });
    };

    auto remove_elem = [&](KState& st, std::size_t idx) {
        if (buf.is_prime_power(idx)) {
            --st.pp_count;
        }
        buf.for_each_prime_power(idx, base_primes, [&](std::uint64_t p, std::uint32_t e) {
            std::int32_t sidx = st.model.index_of_small_prime(p);
            if (sidx >= 0) {
                std::size_t si = static_cast<std::size_t>(sidx);
                --st.freq[si][e];
                if (e == st.max_e[si] && st.freq[si][e] == 0) {
                    st.current_hash ^= erdos677::zobrist_pp(p, st.max_e[si]);
                    std::uint8_t ne = static_cast<std::uint8_t>(e - 1);
                    while (ne > 0 && st.freq[si][ne] == 0) {
                        --ne;
                    }
                    st.max_e[si] = ne;
                    if (ne > 0) {
                        st.current_hash ^= erdos677::zobrist_pp(p, ne);
                    }
                }
            } else {
                st.current_hash ^= erdos677::zobrist_pp(p, e);
            }
        });
    };

    const std::uint64_t total_windows = cfg.n_max + 1ULL;
    bool initialized = false;
    std::uint64_t hits_verified = 0;

    for (std::uint64_t seg_w_start = 0; seg_w_start < total_windows; seg_w_start += cfg.seg_size) {
        std::uint64_t seg_w_end = std::min(total_windows, seg_w_start + cfg.seg_size);
        std::uint64_t elem_lo = seg_w_start + 1;
        std::uint64_t elem_hi = seg_w_end + cfg.k_max + 1;
        buf.factor_range(elem_lo, elem_hi, base_primes);

        if (!initialized) {
            for (auto& st : states) {
                for (std::uint32_t j = 0; j < st.k; ++j) {
                    add_elem(st, j);
                }
            }
            initialized = true;
        }

        for (std::uint64_t w = seg_w_start; w < seg_w_end; ++w) {
            const std::size_t w_idx = static_cast<std::size_t>(w - seg_w_start);

            // Check upper windows against shared Zobrist table (strict disjointness w >= slot.n + slot.k).
            for (const auto& st : states) {
                if (st.pp_count != 0) {
                    continue;
                }
                shared_table.for_each_match(st.current_hash.h1, st.current_hash.h2, [&](const HashSlot& slot) {
                    const std::uint32_t k_lower = static_cast<std::uint32_t>(slot.m_max);
                    if (w < slot.n + k_lower) {
                        return;
                    }
                    auto vec_n = erdos677::window_valuation_vector(slot.n, k_lower, base_primes);
                    auto vec_m = erdos677::window_valuation_vector(w, st.k, base_primes);
                    if (!erdos677::valuation_vectors_equal(vec_n, vec_m)) {
                        return;
                    }
                    if (k_lower == st.k) {
                        bool ok = erdos677::invoke_python_verifier(
                            cfg.verifier_path, slot.n, w, st.k, false, st.k < 5);
                        if (!ok) {
                            std::cerr << "[FATAL] verify_677.py rejected exact shared-k hit\n";
                            std::exit(2);
                        }
                        ++hits_verified;
                        std::cout << "[CONFIRMED COUNTEREXAMPLE] n=" << slot.n
                                  << " m=" << w << " k=" << st.k << "\n";
                    } else if (k_lower > st.k) {
                        bool ok = erdos677::invoke_varlen_verifier(
                            cfg.varlen_verifier_path, slot.n, k_lower, w, st.k);
                        if (!ok) {
                            std::cerr << "[FATAL] verify_varlen_677.py rejected exact shared-k hit\n";
                            std::exit(2);
                        }
                        ++hits_verified;
                        std::cout << "[CONFIRMED VARLEN HIT] n=" << slot.n
                                  << " k=" << k_lower << " m=" << w << " l=" << st.k << "\n";
                    }
                });
            }

            // Insert all (n=w, k) windows into shared Zobrist table.
            for (const auto& st : states) {
                shared_table.insert(st.current_hash.h1, st.current_hash.h2, w, st.k);
            }

            // Slide all k windows forward.
            if (w < cfg.n_max) {
                for (auto& st : states) {
                    remove_elem(st, w_idx);
                    add_elem(st, w_idx + st.k);
                }
            }
        }
    }

    const double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!cfg.quiet) {
        std::cout << "[engine_a_shared_k] k_range=[" << cfg.k_min << "," << cfg.k_max << "]"
                  << " n_max=" << cfg.n_max
                  << " table_entries=" << shared_table.size()
                  << " verified=" << hits_verified
                  << " time=" << std::fixed << std::setprecision(3) << elapsed << "s\n";
    }
    return 0;
}

void print_usage(const char* prog) {
    std::cerr << "Usage: " << prog
              << " [--k-min 5] [--k-max 40] [--n-max 10000000]"
              << " [--checkpoint path] [--csv-out path] [--counterexample-out path]"
              << " [--verifier path] [--varlen-verifier path] [--seg-size 262144]"
              << " [--shared-k-control] [--test-allow-overlap] [--quiet]\n";
}

bool parse_args(int argc, char** argv, EngineAConfig& cfg) {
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
            cfg.k_min_set = true;
        } else if (arg == "--k-max") {
            const char* v = need_val("--k-max");
            if (!v) return false;
            cfg.k_max = static_cast<std::uint32_t>(std::stoul(v));
            cfg.k_max_set = true;
        } else if (arg == "--n-max") {
            const char* v = need_val("--n-max");
            if (!v) return false;
            cfg.n_max = std::stoull(v);
            cfg.n_max_set = true;
        } else if (arg == "--checkpoint") {
            const char* v = need_val("--checkpoint");
            if (!v) return false;
            cfg.checkpoint_path = v;
        } else if (arg == "--csv-out") {
            const char* v = need_val("--csv-out");
            if (!v) return false;
            cfg.csv_out_path = v;
        } else if (arg == "--counterexample-out") {
            const char* v = need_val("--counterexample-out");
            if (!v) return false;
            cfg.counterexample_out = v;
            cfg.custom_ce_out = true;
        } else if (arg == "--verifier") {
            const char* v = need_val("--verifier");
            if (!v) return false;
            cfg.verifier_path = v;
        } else if (arg == "--varlen-verifier") {
            const char* v = need_val("--varlen-verifier");
            if (!v) return false;
            cfg.varlen_verifier_path = v;
        } else if (arg == "--seg-size") {
            const char* v = need_val("--seg-size");
            if (!v) return false;
            cfg.seg_size = static_cast<std::size_t>(std::stoull(v));
        } else if (arg == "--shared-k-control") {
            cfg.shared_k_control = true;
        } else if (arg == "--test-allow-overlap") {
            cfg.test_allow_overlap = true;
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
    if (cfg.shared_k_control) {
        if (!cfg.k_min_set) cfg.k_min = 2;
        if (!cfg.k_max_set) cfg.k_max = 7;
        if (!cfg.n_max_set) cfg.n_max = 2000;
        if (cfg.k_min < 2) {
            std::cerr << "--shared-k-control requires k_min >= 2\n";
            return false;
        }
    } else if (!cfg.test_allow_overlap && cfg.k_min < 5) {
        std::cerr << "k_min must be >= 5 unless --test-allow-overlap is set\n";
        return false;
    }
    if (cfg.k_min < 1 || cfg.k_max < cfg.k_min || cfg.seg_size < 1024) {
        std::cerr << "Invalid k range or seg_size\n";
        return false;
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    EngineAConfig cfg;
    if (!parse_args(argc, argv, cfg)) {
        return 1;
    }

    const std::uint64_t max_elem = cfg.n_max + cfg.k_max + 16ULL;
    const std::uint64_t prime_limit = std::max<std::uint64_t>(10000ULL, erdos677::isqrt_u64(max_elem) + 100ULL);
    const std::vector<std::uint32_t> base_primes = erdos677::sieve_primes(prime_limit);

    if (cfg.shared_k_control) {
        return run_shared_k_control(cfg, base_primes);
    }

    std::vector<KStats> results;
    bool found_real_counterexample = false;

    for (std::uint32_t k = cfg.k_min; k <= cfg.k_max; ++k) {
        KStats ks = run_for_k(k, cfg, base_primes, found_real_counterexample);
        results.push_back(ks);

        if (!cfg.quiet) {
            std::cout << "[engine_a] k=" << ks.k
                      << " n_max=" << ks.n_max
                      << " checked=" << ks.windows_checked
                      << " pruned_L1=" << ks.pruned_lemma1
                      << " pruned_L3=" << ks.pruned_lemma3
                      << " surviving=" << ks.surviving_lower_windows
                      << " rej_L2=" << ks.upper_rejected_lemma2
                      << " hits=" << ks.hash_hits
                      << " verified=" << ks.verified_collisions
                      << " n_certified=" << ks.n_certified_unbounded_m
                      << " max_active=" << ks.max_active_table_size
                      << " time=" << std::fixed << std::setprecision(3) << ks.elapsed_sec << "s\n";
        }

        if (!cfg.checkpoint_path.empty()) {
            std::string err;
            if (!erdos677::atomic_write_file(cfg.checkpoint_path, build_checkpoint_json(cfg, results), err)) {
                std::cerr << "[ERROR] Checkpoint write failed: " << err << "\n";
                return 1;
            }
        }

        if (!cfg.csv_out_path.empty() && !cfg.test_allow_overlap) {
            if (!erdos677::append_frontier_csv_row(
                    cfg.csv_out_path,
                    "engine_a_zobrist",
                    ks.k,
                    0ULL,
                    ks.n_max,
                    ks.n_certified_unbounded_m,
                    ks.windows_checked,
                    ks.pruned_lemma1,
                    ks.pruned_lemma3,
                    ks.surviving_lower_windows,
                    ks.upper_rejected_lemma2,
                    ks.hash_hits,
                    ks.verified_collisions,
                    ks.elapsed_sec,
                    erdos677::get_max_rss_bytes(),
                    cfg.checkpoint_path)) {
                std::cerr << "[WARN] Failed appending CSV row to " << cfg.csv_out_path << "\n";
            }
        }

        if (found_real_counterexample) {
            break;
        }
    }

    return 0;
}
