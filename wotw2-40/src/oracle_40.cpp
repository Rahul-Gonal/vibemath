#include "oracle_40.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>

namespace wow40 {
namespace {

inline std::uint64_t splitmix64(std::uint64_t& state) {
    state += 0x9e3779b97f4a7c15ULL;
    std::uint64_t z = state;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

inline std::uint64_t full_mask(int n) {
    if (n <= 0) return 0ULL;
    if (n >= 64) return ~0ULL;
    return (1ULL << n) - 1ULL;
}

// Fast greedy Stage 1 path-cover builder with Warnsdorff + Posa rotation.
bool greedy_path_cover(const std::uint64_t* adj, int n, int max_paths,
                       std::vector<std::pair<int, int>>& edges_out) {
    if (n <= 0 || max_paths <= 0) return false;
    if (n == 1) {
        edges_out.clear();
        return max_paths >= 1;
    }

    const std::uint64_t all = full_mask(n);
    std::vector<int> path;
    path.reserve(static_cast<std::size_t>(n));
    std::vector<std::pair<int, int>> best_edges;
    best_edges.reserve(static_cast<std::size_t>(n));

    for (int restart = 0; restart < 32; ++restart) {
        std::uint64_t rng = 0x123456789abcdef0ULL ^ (static_cast<std::uint64_t>(restart) * 0x9e3779b97f4a7c15ULL);
        std::uint64_t unvis = all;
        int paths = 0;
        best_edges.clear();

        while (unvis != 0ULL) {
            if (paths >= max_paths) break;

            // Choose start vertex in unvis
            int start = -1;
            if (restart == 0) {
                int best_deg = n + 1;
                std::uint64_t tmp = unvis;
                while (tmp != 0ULL) {
                    int v = std::countr_zero(tmp);
                    int d = std::popcount(adj[v] & unvis);
                    if (d < best_deg) {
                        best_deg = d;
                        start = v;
                        if (d == 0) break;
                    }
                    tmp &= (tmp - 1ULL);
                }
            } else {
                // Bias toward low-degree vertices with randomized tie-breaking
                int min_deg = n + 1;
                std::array<int, 64> cands{};
                int c_cnt = 0;
                std::uint64_t tmp = unvis;
                while (tmp != 0ULL) {
                    int v = std::countr_zero(tmp);
                    int d = std::popcount(adj[v] & unvis);
                    if (d < min_deg) {
                        min_deg = d;
                        c_cnt = 0;
                        cands[static_cast<std::size_t>(c_cnt++)] = v;
                    } else if (d == min_deg) {
                        cands[static_cast<std::size_t>(c_cnt++)] = v;
                    }
                    tmp &= (tmp - 1ULL);
                }
                if (restart % 4 == 3 && std::popcount(unvis) > 1) {
                    // Occasional pure random pick among unvisited
                    int k = static_cast<int>(splitmix64(rng) % static_cast<std::uint64_t>(std::popcount(unvis)));
                    std::uint64_t t2 = unvis;
                    while (k-- > 0) t2 &= (t2 - 1ULL);
                    start = std::countr_zero(t2);
                } else {
                    start = cands[splitmix64(rng) % static_cast<std::size_t>(c_cnt)];
                }
            }

            path.clear();
            path.push_back(start);
            unvis &= ~(1ULL << start);
            ++paths;

            auto extend_tail = [&]() -> bool {
                int tail = path.back();
                std::uint64_t cand = adj[tail] & unvis;
                if (cand == 0ULL) return false;
                int min_deg = n + 1;
                std::array<int, 64> picks{};
                int p_cnt = 0;
                while (cand != 0ULL) {
                    int w = std::countr_zero(cand);
                    int d = std::popcount(adj[w] & unvis);
                    if (d < min_deg) {
                        min_deg = d;
                        p_cnt = 0;
                        picks[static_cast<std::size_t>(p_cnt++)] = w;
                    } else if (d == min_deg) {
                        picks[static_cast<std::size_t>(p_cnt++)] = w;
                    }
                    cand &= (cand - 1ULL);
                }
                int nxt = (restart == 0) ? picks[0]
                                         : picks[splitmix64(rng) % static_cast<std::size_t>(p_cnt)];
                path.push_back(nxt);
                unvis &= ~(1ULL << nxt);
                return true;
            };

            auto try_posa_tail = [&]() -> bool {
                int L = static_cast<int>(path.size());
                if (L < 3) return false;
                int tail = path.back();
                for (int idx = 0; idx <= L - 2; ++idx) {
                    if (((adj[tail] >> path[static_cast<std::size_t>(idx)]) & 1ULL) != 0ULL) {
                        int nxt_node = path[static_cast<std::size_t>(idx + 1)];
                        if ((adj[nxt_node] & unvis) != 0ULL) {
                            std::reverse(path.begin() + idx + 1, path.end());
                            return true;
                        }
                    }
                }
                return false;
            };

            while (unvis != 0ULL) {
                if (extend_tail()) continue;
                std::reverse(path.begin(), path.end());
                if (extend_tail()) continue;
                if (try_posa_tail()) continue;
                std::reverse(path.begin(), path.end());
                if (try_posa_tail()) continue;
                break;
            }

            for (std::size_t i = 0; i + 1 < path.size(); ++i) {
                int a = path[i];
                int b = path[i + 1];
                if (a > b) std::swap(a, b);
                best_edges.emplace_back(a, b);
            }
        }

        if (unvis == 0ULL && paths <= max_paths) {
            std::size_t target_edges = static_cast<std::size_t>(n - max_paths);
            if (best_edges.size() > target_edges) {
                best_edges.resize(target_edges);
            }
            edges_out = best_edges;
            return true;
        }
    }
    return false;
}

// Fast Hamiltonian path DP (max_paths == 1, n <= 22) skipping unreachable masks.
bool has_ham_path_dp(const std::uint64_t* adj, int n,
                     std::vector<std::pair<int, int>>* edges_out) {
    if (n <= 1) {
        if (edges_out) edges_out->clear();
        return true;
    }
    const std::size_t total = std::size_t{1} << n;
    thread_local std::vector<std::uint32_t> reach;
    reach.assign(total, 0U);

    for (int v = 0; v < n; ++v) {
        reach[std::size_t{1} << v] = 1U << v;
    }
    const std::uint32_t full = static_cast<std::uint32_t>(total - 1);
    std::array<std::uint32_t, 24> adj32{};
    for (int v = 0; v < n; ++v) {
        adj32[static_cast<std::size_t>(v)] = static_cast<std::uint32_t>(adj[v] & full);
    }

    for (std::uint32_t mask = 1; mask < full; ++mask) {
        std::uint32_t ends = reach[mask];
        if (ends == 0U) continue;
        std::uint32_t rem = full ^ mask;
        while (rem != 0U) {
            int u = std::countr_zero(rem);
            if ((ends & adj32[static_cast<std::size_t>(u)]) != 0U) {
                reach[mask | (1U << u)] |= (1U << u);
            }
            rem &= (rem - 1U);
        }
    }

    if (reach[full] == 0U) return false;
    if (edges_out != nullptr) {
        edges_out->clear();
        std::uint32_t mask = full;
        int cur = std::countr_zero(reach[full]);
        while (true) {
            std::uint32_t pmask = mask ^ (1U << cur);
            if (pmask == 0U) break;
            std::uint32_t prevs = reach[pmask] & adj32[static_cast<std::size_t>(cur)];
            int nxt = std::countr_zero(prevs);
            edges_out->emplace_back(std::min(cur, nxt), std::max(cur, nxt));
            mask = pmask;
            cur = nxt;
        }
    }
    return true;
}

// Exact bitmask DP path cover for n <= 22.
int path_cover_dp_cpp(const std::uint64_t* adj, int n,
                      std::vector<std::pair<int, int>>* edges_out) {
    if (n <= 1) {
        if (edges_out) edges_out->clear();
        return n;
    }

    const std::size_t total = std::size_t{1} << n;
    thread_local std::vector<std::uint8_t> dp_cnt;
    thread_local std::vector<std::uint32_t> dp_ends;
    dp_cnt.assign(total, static_cast<std::uint8_t>(n + 1));
    dp_ends.assign(total, 0U);

    for (int v = 0; v < n; ++v) {
        std::size_t bit = std::size_t{1} << v;
        dp_cnt[bit] = 1;
        dp_ends[bit] = static_cast<std::uint32_t>(bit);
    }

    const std::uint32_t full = static_cast<std::uint32_t>(total - 1);
    std::array<std::uint32_t, 24> adj32{};
    for (int v = 0; v < n; ++v) {
        adj32[static_cast<std::size_t>(v)] = static_cast<std::uint32_t>(adj[v] & full);
    }

    for (std::uint32_t mask = 1; mask < full; ++mask) {
        std::uint8_t k = dp_cnt[mask];
        std::uint32_t ends = dp_ends[mask];
        std::uint32_t rem = full ^ mask;
        while (rem != 0U) {
            int u = std::countr_zero(rem);
            std::uint32_t lsb = 1U << u;
            std::uint32_t nmask = mask | lsb;
            std::uint8_t nk = (ends & adj32[static_cast<std::size_t>(u)]) ? k : static_cast<std::uint8_t>(k + 1);
            std::uint8_t cur = dp_cnt[nmask];
            if (nk < cur) {
                dp_cnt[nmask] = nk;
                dp_ends[nmask] = lsb;
            } else if (nk == cur) {
                dp_ends[nmask] |= lsb;
            }
            rem &= (rem - 1U);
        }
    }

    int opt_p = static_cast<int>(dp_cnt[full]);
    if (edges_out != nullptr) {
        edges_out->clear();
        std::uint32_t mask = full;
        std::uint8_t need_k = dp_cnt[full];
        int cur_end = -1;
        while (mask != 0U) {
            int u = (cur_end >= 0) ? cur_end : std::countr_zero(dp_ends[mask]);
            std::uint32_t pmask = mask ^ (1U << u);
            if (pmask == 0U) break;
            if (dp_cnt[pmask] == need_k && (dp_ends[pmask] & adj32[static_cast<std::size_t>(u)]) != 0U) {
                int v = std::countr_zero(dp_ends[pmask] & adj32[static_cast<std::size_t>(u)]);
                int a = std::min(u, v);
                int b = std::max(u, v);
                edges_out->emplace_back(a, b);
                mask = pmask;
                cur_end = v;
            } else {
                mask = pmask;
                --need_k;
                cur_end = -1;
            }
        }
    }
    return opt_p;
}

struct PcMemoKey {
    std::uint64_t unvis;
    std::uint32_t packed;  // (tag << 16) | (tip1+1 << 8) | (tip2+1)

    bool operator==(const PcMemoKey& o) const noexcept {
        return unvis == o.unvis && packed == o.packed;
    }
};

struct PcMemoHash {
    std::size_t operator()(const PcMemoKey& k) const noexcept {
        std::uint64_t h = k.unvis * 0x9e3779b97f4a7c15ULL;
        h ^= static_cast<std::uint64_t>(k.packed) * 0xbf58476d1ce4e5b9ULL;
        return static_cast<std::size_t>(h ^ (h >> 30));
    }
};

// Exact branch-and-bound path cover solver for n > 22 (or bounded tabu mode).
struct PathCoverBnB {
    const std::uint64_t* adj;
    int n;
    std::vector<std::pair<int, int>> witness;
    std::unordered_map<PcMemoKey, int, PcMemoHash> failed_memo;
    std::uint64_t nodes_visited = 0;
    std::uint64_t node_limit = 0;
    bool aborted = false;

    static PcMemoKey make_key(std::uint8_t tag, std::uint64_t unvis, int tip1, int tip2) {
        std::uint32_t p = (static_cast<std::uint32_t>(tag) << 16) |
                          (static_cast<std::uint32_t>(tip1 + 1) << 8) |
                          static_cast<std::uint32_t>(tip2 + 1);
        return PcMemoKey{unvis, p};
    }

    bool is_failed(std::uint8_t tag, std::uint64_t unvis, int tip1, int tip2, int budget) const {
        auto it = failed_memo.find(make_key(tag, unvis, tip1, tip2));
        return it != failed_memo.end() && it->second >= budget;
    }

    void mark_failed(std::uint8_t tag, std::uint64_t unvis, int tip1, int tip2, int budget) {
        if (aborted) return;
        if (failed_memo.size() < 300000) {
            auto key = make_key(tag, unvis, tip1, tip2);
            auto it = failed_memo.find(key);
            if (it == failed_memo.end() || budget > it->second) {
                failed_memo[key] = budget;
            }
        }
    }

    int lower_bound_remaining(std::uint64_t unvis, int tip1, int tip2) const {
        if (unvis == 0ULL) return 0;
        std::uint64_t tip_reach = 0ULL;
        int num_tips = 0;
        int active_touch = 0;
        if (tip1 >= 0) {
            tip_reach |= adj[tip1];
            ++num_tips;
            if ((adj[tip1] & unvis) != 0ULL) ++active_touch;
        }
        if (tip2 >= 0) {
            tip_reach |= adj[tip2];
            ++num_tips;
            if ((adj[tip2] & unvis) != 0ULL) ++active_touch;
        }

        int isolated_cnt = 0;
        int deg1_cnt = 0;
        std::uint64_t tmp = unvis;
        while (tmp != 0ULL) {
            int w = std::countr_zero(tmp);
            std::uint64_t lsb = 1ULL << w;
            if ((tip_reach & lsb) == 0ULL) {
                int d = std::popcount(adj[w] & unvis);
                if (d == 0) ++isolated_cnt;
                else if (d == 1) ++deg1_cnt;
            }
            tmp &= (tmp - 1ULL);
        }
        int rem_deg1 = std::max(0, deg1_cnt - num_tips);
        int lb = isolated_cnt + (rem_deg1 + 1) / 2;

        // Greedy independent-set lower bound
        std::uint64_t rem_ind = unvis;
        int ind_sz = 0;
        while (rem_ind != 0ULL) {
            int best_w = -1;
            int best_d = n + 1;
            std::uint64_t t2 = rem_ind;
            while (t2 != 0ULL) {
                int w = std::countr_zero(t2);
                int d = std::popcount(adj[w] & rem_ind);
                if (d < best_d) {
                    best_d = d;
                    best_w = w;
                    if (d == 0) break;
                }
                t2 &= (t2 - 1ULL);
            }
            ++ind_sz;
            rem_ind &= ~((1ULL << best_w) | adj[best_w]);
        }
        int non_ind = std::popcount(unvis) - ind_sz;
        lb = std::max(lb, ind_sz - non_ind - active_touch);
        if (num_tips == 0) lb = std::max(1, lb);
        return lb;
    }

    int sorted_nbrs(int u, std::uint64_t mask, std::array<int, 64>& out) const {
        std::uint64_t cand = adj[u] & mask;
        int cnt = 0;
        while (cand != 0ULL) {
            int w = std::countr_zero(cand);
            out[static_cast<std::size_t>(cnt++)] = w;
            cand &= (cand - 1ULL);
        }
        std::sort(out.begin(), out.begin() + cnt, [&](int a, int b) {
            return std::popcount(adj[a] & mask) < std::popcount(adj[b] & mask);
        });
        return cnt;
    }

    bool can_cover(std::uint64_t unvis, int budget) {
        if (unvis == 0ULL) return true;
        if (budget <= 0) return false;
        if (node_limit > 0 && ++nodes_visited > node_limit) {
            aborted = true;
            return false;
        }
        if (is_failed(0, unvis, -1, -1, budget)) return false;
        if (lower_bound_remaining(unvis, -1, -1) > budget) {
            mark_failed(0, unvis, -1, -1, budget);
            return false;
        }

        int s = std::countr_zero(unvis);
        std::uint64_t rem = unvis ^ (1ULL << s);
        if (rem == 0ULL) return budget >= 1;

        std::array<int, 64> nbrs{};
        int cnt = sorted_nbrs(s, rem, nbrs);

        // 2-branch extensions from s (u1 < u2)
        for (int i = 0; i < cnt; ++i) {
            for (int j = i + 1; j < cnt; ++j) {
                int a = nbrs[static_cast<std::size_t>(i)];
                int b = nbrs[static_cast<std::size_t>(j)];
                if (a > b) std::swap(a, b);
                std::size_t mark = witness.size();
                witness.emplace_back(std::min(s, a), std::max(s, a));
                witness.emplace_back(std::min(s, b), std::max(s, b));
                std::uint64_t rem2 = rem ^ (1ULL << a) ^ (1ULL << b);
                if (extend_two(a, b, rem2, budget - 1)) return true;
                if (aborted) return false;
                witness.resize(mark);
            }
        }

        // 1-branch extension from s
        for (int i = 0; i < cnt; ++i) {
            int a = nbrs[static_cast<std::size_t>(i)];
            std::size_t mark = witness.size();
            witness.emplace_back(std::min(s, a), std::max(s, a));
            if (extend_one(a, rem ^ (1ULL << a), budget - 1)) return true;
            if (aborted) return false;
            witness.resize(mark);
        }

        // Singleton path {s}
        if (can_cover(rem, budget - 1)) return true;
        if (aborted) return false;
        mark_failed(0, unvis, -1, -1, budget);
        return false;
    }

    bool extend_one(int tip, std::uint64_t unvis, int rem_budget) {
        if (unvis == 0ULL) return true;
        if (node_limit > 0 && ++nodes_visited > node_limit) {
            aborted = true;
            return false;
        }
        if (is_failed(1, unvis, tip, -1, rem_budget)) return false;
        if (lower_bound_remaining(unvis, tip, -1) > rem_budget) {
            mark_failed(1, unvis, tip, -1, rem_budget);
            return false;
        }
        if (rem_budget > 0) {
            if (can_cover(unvis, rem_budget)) return true;
            if (aborted) return false;
        }
        std::array<int, 64> nbrs{};
        int cnt = sorted_nbrs(tip, unvis, nbrs);
        for (int i = 0; i < cnt; ++i) {
            int nxt = nbrs[static_cast<std::size_t>(i)];
            std::size_t mark = witness.size();
            witness.emplace_back(std::min(tip, nxt), std::max(tip, nxt));
            if (extend_one(nxt, unvis ^ (1ULL << nxt), rem_budget)) return true;
            if (aborted) return false;
            witness.resize(mark);
        }
        mark_failed(1, unvis, tip, -1, rem_budget);
        return false;
    }

    bool extend_two(int tip1, int tip2, std::uint64_t unvis, int rem_budget) {
        if (unvis == 0ULL) return true;
        if (node_limit > 0 && ++nodes_visited > node_limit) {
            aborted = true;
            return false;
        }
        if (is_failed(2, unvis, tip1, tip2, rem_budget)) return false;
        if (lower_bound_remaining(unvis, tip1, tip2) > rem_budget) {
            mark_failed(2, unvis, tip1, tip2, rem_budget);
            return false;
        }
        if (extend_one(tip2, unvis, rem_budget)) return true;
        if (aborted) return false;
        std::array<int, 64> nbrs{};
        int cnt = sorted_nbrs(tip1, unvis, nbrs);
        for (int i = 0; i < cnt; ++i) {
            int nxt = nbrs[static_cast<std::size_t>(i)];
            std::size_t mark = witness.size();
            witness.emplace_back(std::min(tip1, nxt), std::max(tip1, nxt));
            if (extend_two(nxt, tip2, unvis ^ (1ULL << nxt), rem_budget)) return true;
            if (aborted) return false;
            witness.resize(mark);
        }
        mark_failed(2, unvis, tip1, tip2, rem_budget);
        return false;
    }
};

// Leaf-peeling acyclicity test on induced subgraph G[mask].
bool is_forest_peel(const std::uint64_t* adj, std::uint64_t mask) {
    std::uint64_t active = mask;
    while (active != 0ULL) {
        std::uint64_t peeled = 0ULL;
        std::uint64_t tmp = active;
        while (tmp != 0ULL) {
            int v = std::countr_zero(tmp);
            if (std::popcount(adj[v] & active) <= 1) {
                peeled |= (1ULL << v);
            }
            tmp &= (tmp - 1ULL);
        }
        if (peeled == 0ULL) return false;
        active ^= peeled;
    }
    return true;
}

// Trim a forest mask down to exact target_sz keeping high-internal-degree vertices.
std::uint64_t trim_forest_mask(const std::uint64_t* adj, std::uint64_t mask, int target_sz) {
    int cur_sz = std::popcount(mask);
    if (cur_sz <= target_sz) return mask;
    // Iteratively drop the vertex in mask with lowest degree inside mask
    std::uint64_t cur = mask;
    while (cur_sz > target_sz) {
        int worst_v = -1;
        int worst_d = 100;
        std::uint64_t tmp = cur;
        while (tmp != 0ULL) {
            int v = std::countr_zero(tmp);
            int d = std::popcount(adj[v] & cur);
            if (d < worst_d) {
                worst_d = d;
                worst_v = v;
                if (d == 0) break;
            }
            tmp &= (tmp - 1ULL);
        }
        cur &= ~(1ULL << worst_v);
        --cur_sz;
    }
    return cur;
}

struct ForestBnB {
    const std::uint64_t* adj;
    int n;
    int target_f;  // >0 when searching for first forest >= target_f; <=0 when maximizing
    int best_sz;
    std::uint64_t best_mask;
    bool stop_early;
    std::uint64_t nodes_visited = 0;
    std::uint64_t node_limit = 0;
    bool aborted = false;

    void dfs(std::uint64_t f_mask, int f_sz, std::uint64_t rem_mask,
             std::array<std::uint8_t, 64> comp_id) {
        if (stop_early || aborted) return;
        if (node_limit > 0 && ++nodes_visited > node_limit) {
            aborted = true;
            return;
        }

        // 1. Eagerly force-include vertices with <= 1 neighbor in (f_mask | rem_mask)
        bool changed = true;
        while (changed) {
            changed = false;
            std::uint64_t pool = f_mask | rem_mask;
            std::uint64_t tmp = rem_mask;
            while (tmp != 0ULL) {
                int v = std::countr_zero(tmp);
                tmp &= (tmp - 1ULL);
                if (std::popcount(adj[v] & pool) <= 1) {
                    std::uint64_t fn = adj[v] & f_mask;
                    if (fn != 0ULL) {
                        int u = std::countr_zero(fn);
                        comp_id[static_cast<std::size_t>(v)] = comp_id[static_cast<std::size_t>(u)];
                    } else {
                        comp_id[static_cast<std::size_t>(v)] = static_cast<std::uint8_t>(v);
                    }
                    f_mask |= (1ULL << v);
                    rem_mask ^= (1ULL << v);
                    ++f_sz;
                    changed = true;
                }
            }
        }

        // 2. Filter out vertices that would touch two neighbors in the same component of f_mask
        std::uint64_t valid_rem = 0ULL;
        std::uint64_t tmp = rem_mask;
        while (tmp != 0ULL) {
            int v = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            std::uint64_t fn = adj[v] & f_mask;
            int fn_cnt = std::popcount(fn);
            if (fn_cnt <= 1) {
                valid_rem |= (1ULL << v);
            } else {
                std::uint64_t seen_comp_bits = 0ULL;
                bool ok = true;
                std::uint64_t t2 = fn;
                while (t2 != 0ULL) {
                    int u = std::countr_zero(t2);
                    std::uint64_t cbit = 1ULL << comp_id[static_cast<std::size_t>(u)];
                    if ((seen_comp_bits & cbit) != 0ULL) {
                        ok = false;
                        break;
                    }
                    seen_comp_bits |= cbit;
                    t2 &= (t2 - 1ULL);
                }
                if (ok) valid_rem |= (1ULL << v);
            }
        }

        int total_possible = f_sz + std::popcount(valid_rem);
        if (target_f > 0) {
            if (total_possible < target_f) return;
            if (f_sz >= target_f) {
                best_sz = f_sz;
                best_mask = trim_forest_mask(adj, f_mask, target_f);
                stop_early = true;
                return;
            }
        } else {
            if (total_possible <= best_sz) return;
        }

        if (valid_rem == 0ULL) {
            if (f_sz > best_sz) {
                best_sz = f_sz;
                best_mask = f_mask;
            }
            if (target_f > 0 && best_sz >= target_f) {
                best_mask = trim_forest_mask(adj, best_mask, target_f);
                stop_early = true;
            }
            return;
        }

        // Fast-path: if entire f_mask | valid_rem is already acyclic, accept immediately
        if (is_forest_peel(adj, f_mask | valid_rem)) {
            int full_sz = total_possible;
            if (full_sz > best_sz) {
                best_sz = full_sz;
                best_mask = f_mask | valid_rem;
            }
            if (target_f > 0 && best_sz >= target_f) {
                best_mask = trim_forest_mask(adj, best_mask, target_f);
                stop_early = true;
            }
            return;
        }

        // Branch on vertex in valid_rem with highest degree in (f_mask | valid_rem)
        std::uint64_t pool = f_mask | valid_rem;
        int best_v = -1;
        int best_deg = -1;
        tmp = valid_rem;
        while (tmp != 0ULL) {
            int v = std::countr_zero(tmp);
            int d = std::popcount(adj[v] & pool);
            if (d > best_deg) {
                best_deg = d;
                best_v = v;
            }
            tmp &= (tmp - 1ULL);
        }

        std::uint64_t bit = 1ULL << best_v;
        std::uint64_t next_rem = valid_rem ^ bit;

        // Branch 1: Include best_v
        std::uint64_t fn = adj[best_v] & f_mask;
        auto next_comp = comp_id;
        if (fn == 0ULL) {
            next_comp[static_cast<std::size_t>(best_v)] = static_cast<std::uint8_t>(best_v);
        } else {
            std::uint64_t merged_cids = 0ULL;
            std::uint64_t t2 = fn;
            while (t2 != 0ULL) {
                int u = std::countr_zero(t2);
                merged_cids |= (1ULL << comp_id[static_cast<std::size_t>(u)]);
                t2 &= (t2 - 1ULL);
            }
            std::uint8_t new_cid = static_cast<std::uint8_t>(std::countr_zero(merged_cids));
            next_comp[static_cast<std::size_t>(best_v)] = new_cid;
            if (std::popcount(merged_cids) > 1) {
                std::uint64_t tf = f_mask;
                while (tf != 0ULL) {
                    int u = std::countr_zero(tf);
                    if ((merged_cids >> next_comp[static_cast<std::size_t>(u)]) & 1ULL) {
                        next_comp[static_cast<std::size_t>(u)] = new_cid;
                    }
                    tf &= (tf - 1ULL);
                }
            }
        }
        dfs(f_mask | bit, f_sz + 1, next_rem, next_comp);
        if (stop_early || aborted) return;

        // Branch 2: Exclude best_v
        dfs(f_mask, f_sz, next_rem, comp_id);
    }
};

struct BipartiteBnB {
    const std::uint64_t* adj;
    int n;
    std::array<int, 64> order{};
    std::array<std::uint64_t, 65> suffix{};
    int best;
    std::uint64_t nodes_visited = 0;
    std::uint64_t node_limit = 0;
    bool aborted = false;

    void dfs(int idx, std::uint64_t x_mask, std::uint64_t y_mask,
             std::uint64_t nx, std::uint64_t ny, int cur_sz) {
        if (aborted) return;
        if (node_limit > 0 && ++nodes_visited > node_limit) {
            aborted = true;
            return;
        }
        if (cur_sz > best) best = cur_sz;
        if (idx == n) return;
        std::uint64_t rem = suffix[static_cast<std::size_t>(idx)];
        if (cur_sz + std::popcount(rem) <= best) return;
        std::uint64_t can_join = (rem & ~nx) | (rem & ~ny);
        if (cur_sz + std::popcount(can_join) <= best) return;

        int v = order[static_cast<std::size_t>(idx)];
        std::uint64_t bit = 1ULL << v;

        if ((nx & bit) == 0ULL) {
            dfs(idx + 1, x_mask | bit, y_mask, nx | adj[v], ny, cur_sz + 1);
        }
        if ((x_mask != 0ULL || y_mask != 0ULL) && (ny & bit) == 0ULL) {
            dfs(idx + 1, x_mask, y_mask | bit, nx, ny | adj[v], cur_sz + 1);
        }
        if (cur_sz + std::popcount(rem ^ bit) > best) {
            dfs(idx + 1, x_mask, y_mask, nx, ny, cur_sz);
        }
    }
};

}  // namespace

bool is_connected(const std::uint64_t* adj, int n, std::uint64_t* comp_mask_out) {
    if (adj == nullptr || n <= 0 || n > 64) {
        if (comp_mask_out) *comp_mask_out = 0ULL;
        return false;
    }
    if (n == 1) {
        if (comp_mask_out) *comp_mask_out = 1ULL;
        return true;
    }
    const std::uint64_t all = full_mask(n);
    std::uint64_t unvisited = all;
    std::uint64_t best_comp = 0ULL;
    int best_sz = n + 1;
    int num_comps = 0;

    while (unvisited != 0ULL) {
        int start = std::countr_zero(unvisited);
        std::uint64_t comp = 1ULL << start;
        std::uint64_t frontier = comp;
        unvisited ^= comp;
        while (frontier != 0ULL) {
            std::uint64_t next_frontier = 0ULL;
            std::uint64_t tmp = frontier;
            while (tmp != 0ULL) {
                int u = std::countr_zero(tmp);
                next_frontier |= (adj[u] & unvisited);
                tmp &= (tmp - 1ULL);
            }
            comp |= next_frontier;
            unvisited ^= next_frontier;
            frontier = next_frontier;
        }
        ++num_comps;
        if (num_comps == 1 && unvisited == 0ULL) {
            if (comp_mask_out) *comp_mask_out = comp;
            return true;
        }
        int sz = std::popcount(comp);
        if (sz < best_sz) {
            best_sz = sz;
            best_comp = comp;
        }
    }
    if (comp_mask_out) *comp_mask_out = best_comp;
    return false;
}

int exact_path_cover(const std::uint64_t* adj, int n,
                     std::vector<std::pair<int, int>>* edges_out) {
    if (adj == nullptr || n <= 0 || n > 64) {
        if (edges_out) edges_out->clear();
        return 0;
    }
    if (n == 1) {
        if (edges_out) edges_out->clear();
        return 1;
    }
    if (n >= 16) {
        // Fast check: if greedy matches lower bound, exact p(G) is known immediately!
        PathCoverBnB lb_helper{adj, n, {}, {}};
        int lb = lb_helper.lower_bound_remaining(full_mask(n), -1, -1);
        std::vector<std::pair<int, int>> g_edges;
        if (greedy_path_cover(adj, n, lb, g_edges)) {
            if (edges_out) *edges_out = std::move(g_edges);
            return lb;
        }
    }
    if (n <= 22) {
        return path_cover_dp_cpp(adj, n, edges_out);
    }
    PathCoverBnB solver{adj, n, {}, {}};
    std::uint64_t all = full_mask(n);
    int start_k = std::max(1, solver.lower_bound_remaining(all, -1, -1));
    for (int k = start_k; k < n; ++k) {
        solver.witness.clear();
        if (solver.can_cover(all, k)) {
            if (edges_out) *edges_out = solver.witness;
            return k;
        }
    }
    if (edges_out) edges_out->clear();
    return n;
}

bool check_path_cover_at_most(const std::uint64_t* adj, int n, int max_paths,
                              std::vector<std::pair<int, int>>* edges_out) {
    if (n == 0) {
        if (edges_out) edges_out->clear();
        return max_paths >= 0;
    }
    if (adj == nullptr || n < 0 || n > 64 || max_paths <= 0) {
        if (edges_out) edges_out->clear();
        return false;
    }
    if (n <= max_paths) {
        if (edges_out) edges_out->clear();
        return true;
    }

    std::vector<std::pair<int, int>> tmp_edges;
    if (greedy_path_cover(adj, n, max_paths, tmp_edges)) {
        if (edges_out) *edges_out = std::move(tmp_edges);
        return true;
    }

    if (n <= 22) {
        if (max_paths == 1) {
            return has_ham_path_dp(adj, n, edges_out);
        }
        std::vector<std::pair<int, int>> dp_edges;
        int opt_p = path_cover_dp_cpp(adj, n, edges_out ? &dp_edges : nullptr);
        if (opt_p <= max_paths) {
            if (edges_out) {
                std::size_t target_edges = static_cast<std::size_t>(n - max_paths);
                if (dp_edges.size() > target_edges) {
                    dp_edges.resize(target_edges);
                }
                *edges_out = std::move(dp_edges);
            }
            return true;
        }
        return false;
    }

    PathCoverBnB solver{adj, n, {}, {}};
    std::uint64_t all = full_mask(n);
    if (solver.can_cover(all, max_paths)) {
        if (edges_out) {
            std::size_t target_edges = static_cast<std::size_t>(n - max_paths);
            if (solver.witness.size() > target_edges) {
                solver.witness.resize(target_edges);
            }
            *edges_out = std::move(solver.witness);
        }
        return true;
    }
    return false;
}

int exact_max_bipartite(const std::uint64_t* adj, int n) {
    if (adj == nullptr || n <= 0 || n > 64) return 0;
    if (n <= 2) return n;
    BipartiteBnB solver{};
    solver.adj = adj;
    solver.n = n;
    solver.best = 2;
    for (int i = 0; i < n; ++i) solver.order[static_cast<std::size_t>(i)] = i;
    std::sort(solver.order.begin(), solver.order.begin() + n, [&](int a, int b) {
        return std::popcount(adj[a]) > std::popcount(adj[b]);
    });
    solver.suffix[static_cast<std::size_t>(n)] = 0ULL;
    for (int i = n - 1; i >= 0; --i) {
        solver.suffix[static_cast<std::size_t>(i)] =
            solver.suffix[static_cast<std::size_t>(i + 1)] | (1ULL << solver.order[static_cast<std::size_t>(i)]);
    }
    solver.dfs(0, 0ULL, 0ULL, 0ULL, 0ULL, 0);
    return solver.best;
}

int exact_max_forest(const std::uint64_t* adj, int n, std::uint64_t* mask_out) {
    if (adj == nullptr || n <= 0 || n > 64) {
        if (mask_out) *mask_out = 0ULL;
        return 0;
    }
    if (n <= 2) {
        if (mask_out) *mask_out = full_mask(n);
        return n;
    }
    // Quick greedy seed (lowest degree in remaining) for stronger initial bound
    std::uint64_t seed_mask = 0ULL;
    std::uint64_t rem = full_mask(n);
    std::array<int, 64> deg_order{};
    for (int i = 0; i < n; ++i) deg_order[static_cast<std::size_t>(i)] = i;
    std::sort(deg_order.begin(), deg_order.begin() + n, [&](int a, int b) {
        return std::popcount(adj[a]) < std::popcount(adj[b]);
    });
    for (int i = 0; i < n; ++i) {
        int v = deg_order[static_cast<std::size_t>(i)];
        std::uint64_t cand = seed_mask | (1ULL << v);
        if (is_forest_peel(adj, cand)) {
            seed_mask = cand;
        }
    }

    ForestBnB solver{};
    solver.adj = adj;
    solver.n = n;
    solver.target_f = 0;
    solver.best_sz = std::max(2, std::popcount(seed_mask));
    solver.best_mask = seed_mask;
    solver.stop_early = false;

    std::array<std::uint8_t, 64> comp_id{};
    for (int i = 0; i < 64; ++i) comp_id[static_cast<std::size_t>(i)] = static_cast<std::uint8_t>(i);
    solver.dfs(0ULL, 0, rem, comp_id);
    if (mask_out) *mask_out = solver.best_mask;
    return solver.best_sz;
}

bool find_forest_at_least(const std::uint64_t* adj, int n, int target_f,
                          std::uint64_t* forest_mask_out) {
    if (target_f <= 0) {
        if (forest_mask_out) *forest_mask_out = 0ULL;
        return true;
    }
    if (adj == nullptr || n <= 0 || n > 64 || target_f > n) return false;
    if (target_f <= 2 && n >= target_f) {
        if (forest_mask_out) *forest_mask_out = full_mask(target_f);
        return true;
    }

    // Quick greedy min-degree pass before launching B&B
    std::array<int, 64> deg_order{};
    for (int i = 0; i < n; ++i) deg_order[static_cast<std::size_t>(i)] = i;
    std::sort(deg_order.begin(), deg_order.begin() + n, [&](int a, int b) {
        return std::popcount(adj[a]) < std::popcount(adj[b]);
    });
    std::uint64_t seed_mask = 0ULL;
    for (int i = 0; i < n; ++i) {
        int v = deg_order[static_cast<std::size_t>(i)];
        std::uint64_t cand = seed_mask | (1ULL << v);
        if (is_forest_peel(adj, cand)) {
            seed_mask = cand;
            if (std::popcount(seed_mask) >= target_f) {
                if (forest_mask_out) *forest_mask_out = trim_forest_mask(adj, seed_mask, target_f);
                return true;
            }
        }
    }

    ForestBnB solver{};
    solver.adj = adj;
    solver.n = n;
    solver.target_f = target_f;
    solver.best_sz = std::popcount(seed_mask);
    solver.best_mask = seed_mask;
    solver.stop_early = false;

    std::array<std::uint8_t, 64> comp_id{};
    for (int i = 0; i < 64; ++i) comp_id[static_cast<std::size_t>(i)] = static_cast<std::uint8_t>(i);
    solver.dfs(0ULL, 0, full_mask(n), comp_id);
    if (solver.stop_early || solver.best_sz >= target_f) {
        if (forest_mask_out) *forest_mask_out = trim_forest_mask(adj, solver.best_mask, target_f);
        return true;
    }
    return false;
}

bool eval_invariants_bounded(const std::uint64_t* adj, int n, std::uint64_t node_limit,
                             int* p_out, int* b_out, int* f_out) {
    if (adj == nullptr || n <= 0 || n > 64) return false;
    if (n <= 20) {
        if (p_out) *p_out = exact_path_cover(adj, n, nullptr);
        if (b_out) *b_out = exact_max_bipartite(adj, n);
        if (f_out) *f_out = exact_max_forest(adj, n, nullptr);
        return true;
    }

    PathCoverBnB solver{adj, n, {}, {}, 0, node_limit, false};
    std::uint64_t all = full_mask(n);
    int lb = std::max(1, solver.lower_bound_remaining(all, -1, -1));
    std::vector<std::pair<int, int>> g_edges;
    int p_val = -1;
    if (greedy_path_cover(adj, n, lb, g_edges)) {
        p_val = lb;
    } else {
        // Check if p <= 1 first via bounded BnB (if lb == 1)
        if (lb == 1) {
            if (solver.can_cover(all, 1)) {
                p_val = 1;
            } else if (solver.aborted) {
                return false;
            }
            lb = 2;
        }
        if (p_val < 0) {
            for (int k = lb; k < n; ++k) {
                if (greedy_path_cover(adj, n, k, g_edges) && k == lb) {
                    p_val = k;
                    break;
                }
                if (solver.can_cover(all, k)) {
                    p_val = k;
                    break;
                }
                if (solver.aborted) return false;
            }
            if (p_val < 0) p_val = n;
        }
    }
    if (p_val < 2) {
        if (p_out) *p_out = p_val;
        return false;
    }

    BipartiteBnB b_solver{};
    b_solver.adj = adj;
    b_solver.n = n;
    b_solver.best = 2;
    for (int i = 0; i < n; ++i) b_solver.order[static_cast<std::size_t>(i)] = i;
    std::sort(b_solver.order.begin(), b_solver.order.begin() + n, [&](int a, int b) {
        return std::popcount(adj[a]) > std::popcount(adj[b]);
    });
    b_solver.suffix[static_cast<std::size_t>(n)] = 0ULL;
    for (int i = n - 1; i >= 0; --i) {
        b_solver.suffix[static_cast<std::size_t>(i)] =
            b_solver.suffix[static_cast<std::size_t>(i + 1)] |
            (1ULL << b_solver.order[static_cast<std::size_t>(i)]);
    }
    b_solver.node_limit = node_limit * 4ULL;
    b_solver.dfs(0, 0ULL, 0ULL, 0ULL, 0ULL, 0);
    if (b_solver.aborted) return false;

    std::uint64_t seed_mask = 0ULL;
    std::array<int, 64> deg_order{};
    for (int i = 0; i < n; ++i) deg_order[static_cast<std::size_t>(i)] = i;
    std::sort(deg_order.begin(), deg_order.begin() + n, [&](int a, int b) {
        return std::popcount(adj[a]) < std::popcount(adj[b]);
    });
    for (int i = 0; i < n; ++i) {
        int v = deg_order[static_cast<std::size_t>(i)];
        std::uint64_t cand = seed_mask | (1ULL << v);
        if (is_forest_peel(adj, cand)) seed_mask = cand;
    }
    ForestBnB f_solver{};
    f_solver.adj = adj;
    f_solver.n = n;
    f_solver.target_f = 0;
    f_solver.best_sz = std::max(2, std::popcount(seed_mask));
    f_solver.best_mask = seed_mask;
    f_solver.stop_early = false;
    f_solver.node_limit = node_limit * 4ULL;
    std::array<std::uint8_t, 64> comp_id{};
    for (int i = 0; i < 64; ++i) comp_id[static_cast<std::size_t>(i)] = static_cast<std::uint8_t>(i);
    f_solver.dfs(0ULL, 0, full_mask(n), comp_id);
    if (f_solver.aborted) return false;

    if (p_out) *p_out = p_val;
    if (b_out) *b_out = b_solver.best;
    if (f_out) *f_out = f_solver.best_sz;
    return true;
}

}  // namespace wow40

extern "C" {

int find_disconnected_cut(const std::uint64_t* adj, int n, std::uint64_t* comp_mask) {
    if (adj == nullptr || n <= 0 || n > 64) {
        if (comp_mask) *comp_mask = 0ULL;
        return 0;
    }
    return wow40::is_connected(adj, n, comp_mask) ? 1 : 0;
}

int check_path_cover_lt(const std::uint64_t* adj, int n, int target_P,
                        int* out_edges, int* num_edges) {
    if (adj == nullptr || n <= 0 || n > 64 || target_P <= 1) {
        if (num_edges) *num_edges = 0;
        return 0;
    }
    std::vector<std::pair<int, int>> edges;
    bool ok = wow40::check_path_cover_at_most(adj, n, target_P - 1, out_edges ? &edges : nullptr);
    if (!ok) {
        if (num_edges) *num_edges = 0;
        return 0;
    }
    if (num_edges) *num_edges = static_cast<int>(edges.size());
    if (out_edges) {
        for (std::size_t i = 0; i < edges.size(); ++i) {
            out_edges[2 * i] = edges[i].first;
            out_edges[2 * i + 1] = edges[i].second;
        }
    }
    return 1;
}

int find_induced_forest_ge(const std::uint64_t* adj, int n, int target_F,
                           std::uint64_t* forest_mask) {
    if (adj == nullptr || n <= 0 || n > 64) {
        if (forest_mask) *forest_mask = 0ULL;
        return 0;
    }
    std::uint64_t mask = 0ULL;
    bool found = wow40::find_forest_at_least(adj, n, target_F, &mask);
    if (forest_mask) *forest_mask = mask;
    return found ? 1 : 0;
}

int find_induced_forests_batch(const std::uint64_t* adj, int n, int target_F,
                               int max_count, std::uint64_t* out_masks) {
    if (adj == nullptr || n <= 0 || n > 64 || max_count <= 0 || !out_masks) return 0;
    std::uint64_t first_mask = 0ULL;
    if (!wow40::find_forest_at_least(adj, n, target_F, &first_mask)) {
        return 0;
    }
    int count = 0;
    out_masks[count++] = first_mask;
    if (max_count == 1 || target_F <= 0 || n <= target_F) return count;

    // Collect vertices of first_mask and iteratively look for additional distinct
    // induced forests of size target_F by dropping one vertex (fast greedy + restricted B&B).
    std::array<int, 64> f_verts{};
    int fv_cnt = 0;
    std::uint64_t tmp = first_mask;
    while (tmp != 0ULL) {
        f_verts[static_cast<std::size_t>(fv_cnt++)] = std::countr_zero(tmp);
        tmp &= (tmp - 1ULL);
    }

    // Sort f_verts by ascending degree inside first_mask or descending global degree
    std::sort(f_verts.begin(), f_verts.begin() + fv_cnt, [&](int a, int b) {
        return std::popcount(adj[a] & first_mask) < std::popcount(adj[b] & first_mask);
    });

    std::uint64_t all = (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int i = 0; i < fv_cnt && count < max_count; ++i) {
        int drop = f_verts[static_cast<std::size_t>(i)];
        std::uint64_t allowed = all ^ (1ULL << drop);
        // Fast greedy min-degree pass on allowed vertices (no heavy B&B!)
        std::array<int, 64> order{};
        int ord_cnt = 0;
        std::uint64_t t2 = allowed;
        while (t2 != 0ULL) {
            int v = std::countr_zero(t2);
            order[static_cast<std::size_t>(ord_cnt++)] = v;
            t2 &= (t2 - 1ULL);
        }
        std::sort(order.begin(), order.begin() + ord_cnt, [&](int a, int b) {
            return std::popcount(adj[a] & allowed) < std::popcount(adj[b] & allowed);
        });
        std::uint64_t seed_mask = 0ULL;
        for (int j = 0; j < ord_cnt; ++j) {
            int v = order[static_cast<std::size_t>(j)];
            std::uint64_t cand = seed_mask | (1ULL << v);
            if (wow40::is_forest_peel(adj, cand)) {
                seed_mask = cand;
                if (std::popcount(seed_mask) >= target_F) break;
            }
        }
        if (std::popcount(seed_mask) >= target_F) {
            std::uint64_t m = wow40::trim_forest_mask(adj, seed_mask, target_F);
            bool dup = false;
            for (int c = 0; c < count; ++c) {
                if (out_masks[c] == m) {
                    dup = true;
                    break;
                }
            }
            if (!dup) out_masks[count++] = m;
        }
    }
    return count;
}

void eval_all_invariants(const std::uint64_t* adj, int n,
                         int* p_out, int* b_out, int* f_out) {
    if (adj == nullptr || n <= 0 || n > 64) {
        if (p_out) *p_out = 0;
        if (b_out) *b_out = 0;
        if (f_out) *f_out = 0;
        return;
    }
    if (p_out) *p_out = wow40::exact_path_cover(adj, n, nullptr);
    if (b_out) *b_out = wow40::exact_max_bipartite(adj, n);
    if (f_out) *f_out = wow40::exact_max_forest(adj, n, nullptr);
}

}  // extern "C"
