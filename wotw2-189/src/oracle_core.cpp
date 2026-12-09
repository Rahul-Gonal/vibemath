#include "oracle_core.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <numeric>
#include <random>
#include <vector>

namespace wotw189 {
namespace {

inline bool is_valid_n(int n) noexcept {
    return n >= 2 && n <= 64;
}

std::uint64_t bfs_reachable(const std::uint64_t* adj, std::uint64_t allowed, int start) noexcept {
    std::uint64_t seen = std::uint64_t{1} << start;
    std::uint64_t frontier = seen;
    while (frontier != 0ULL) {
        std::uint64_t next_f = 0ULL;
        std::uint64_t f = frontier;
        while (f != 0ULL) {
            int u = std::countr_zero(f);
            f &= f - 1ULL;
            next_f |= adj[u] & allowed & ~seen;
        }
        seen |= next_f;
        frontier = next_f;
    }
    return seen;
}

bool can_complete_bnb(
    const std::uint64_t* adj,
    int curr,
    std::uint64_t unvisited
) noexcept {
    if (unvisited == 0ULL) {
        return true;
    }
    const std::uint64_t active = unvisited | (std::uint64_t{1} << curr);
    const std::uint64_t seen = bfs_reachable(adj, active, curr);
    if ((seen & unvisited) != unvisited) {
        return false;
    }

    const int unvis_cnt = std::popcount(unvisited);
    if (unvis_cnt >= 2) {
        int deg1_cnt = 0;
        std::uint64_t rem = unvisited;
        while (rem != 0ULL) {
            int u = std::countr_zero(rem);
            rem &= rem - 1ULL;
            std::uint64_t nbrs = adj[u] & active;
            int d = std::popcount(nbrs);
            if (d == 0) {
                return false;
            }
            if (d == 1) {
                if (nbrs == (std::uint64_t{1} << curr)) {
                    return false;
                }
                ++deg1_cnt;
                if (deg1_cnt > 1) {
                    return false;
                }
            }
        }
    }

    if (unvis_cnt >= 4) {
        // 1-cut check
        std::uint64_t rem = unvisited;
        while (rem != 0ULL) {
            std::uint64_t bit_a = rem & -rem;
            rem ^= bit_a;
            std::uint64_t sub = active ^ bit_a;
            std::uint64_t comp1 = bfs_reachable(adj, sub, curr);
            std::uint64_t rest = sub ^ comp1;
            if (rest != 0ULL) {
                int r0 = std::countr_zero(rest);
                std::uint64_t comp2 = bfs_reachable(adj, rest, r0);
                if (comp2 != rest) {
                    return false;
                }
            }
        }

        // Exact neighborhood & high-degree cut-set pruning:
        // Removing any cut S from G[active] leaves <= |S| + (curr in S ? 0 : 1) components.
        auto check_cut_ok = [&](std::uint64_t S) -> bool {
            S &= active;
            if (S == 0ULL || S == active) {
                return true;
            }
            std::uint64_t rem_g = active & ~S;
            int comps = 0;
            int limit = std::popcount(S) + (((S >> curr) & 1ULL) ? 0 : 1);
            while (rem_g != 0ULL) {
                ++comps;
                if (comps > limit) {
                    return false;
                }
                int start = std::countr_zero(rem_g);
                std::uint64_t comp = bfs_reachable(adj, rem_g, start);
                rem_g &= ~comp;
            }
            return true;
        };

        // Check neighborhood of lowest-degree vertex in unvisited, and top-k hubs in active
        int min_u = -1;
        int min_d = 999;
        std::array<std::pair<int, int>, 64> degs{};
        int acnt = 0;
        std::uint64_t ar = active;
        while (ar != 0ULL) {
            int v = std::countr_zero(ar);
            ar &= ar - 1ULL;
            int d = std::popcount(adj[v] & active);
            degs[acnt++] = {d, v};
            if (v != curr && d < min_d) {
                min_d = d;
                min_u = v;
            }
        }
        if (min_u >= 0 && !check_cut_ok(adj[min_u] & active)) {
            return false;
        }
        std::sort(degs.begin(), degs.begin() + acnt, [](const auto& a, const auto& b) {
            return a.first > b.first;
        });
        std::uint64_t hub_s = 0ULL;
        int max_k = std::min(acnt - 2, 10);
        for (int k = 0; k < max_k; ++k) {
            hub_s |= (std::uint64_t{1} << degs[k].second);
            if (k >= 1 && !check_cut_ok(hub_s)) {
                return false;
            }
        }
    }
    return true;
}

bool bnb_dfs(
    const std::uint64_t* adj,
    std::uint64_t all_mask,
    int curr,
    std::uint64_t visited,
    std::vector<int>& path
) {
    const std::uint64_t unvisited = all_mask ^ visited;
    if (unvisited == 0ULL) {
        return true;
    }
    if (!can_complete_bnb(adj, curr, unvisited)) {
        return false;
    }

    std::uint64_t cand_mask = adj[curr] & unvisited;
    std::array<std::pair<int, int>, 64> cands{};
    int cnt = 0;
    while (cand_mask != 0ULL) {
        int v = std::countr_zero(cand_mask);
        cand_mask &= cand_mask - 1ULL;
        int rem_deg = std::popcount(adj[v] & unvisited);
        cands[cnt++] = {rem_deg, v};
    }
    std::sort(cands.begin(), cands.begin() + cnt);

    for (int i = 0; i < cnt; ++i) {
        int nxt = cands[i].second;
        path.push_back(nxt);
        if (bnb_dfs(adj, all_mask, nxt, visited | (std::uint64_t{1} << nxt), path)) {
            return true;
        }
        path.pop_back();
    }
    return false;
}

bool held_karp_exact(const std::uint64_t* adj, int n, std::vector<int>& out_path) {
    const std::uint32_t all_mask = (n == 32) ? ~std::uint32_t{0} : ((std::uint32_t{1} << n) - 1U);
    std::array<std::uint32_t, 24> adj32{};
    for (int i = 0; i < n; ++i) {
        adj32[i] = static_cast<std::uint32_t>(adj[i] & all_mask);
    }

    std::vector<std::uint32_t> dp(std::size_t{1} << n, 0U);
    for (int v = 0; v < n; ++v) {
        dp[std::uint32_t{1} << v] = std::uint32_t{1} << v;
    }

    for (std::uint32_t mask = 1U; mask < all_mask; ++mask) {
        std::uint32_t ends = dp[mask];
        if (ends == 0U) {
            continue;
        }
        std::uint32_t reach = 0U;
        std::uint32_t e = ends;
        while (e != 0U) {
            int u = std::countr_zero(e);
            e &= e - 1U;
            reach |= adj32[u];
        }
        reach &= (all_mask ^ mask);
        while (reach != 0U) {
            std::uint32_t bit = reach & -reach;
            reach ^= bit;
            dp[mask | bit] |= bit;
        }
    }

    if (dp[all_mask] == 0U) {
        out_path.clear();
        return false;
    }

    out_path.assign(n, -1);
    std::uint32_t mask = all_mask;
    int cur = std::countr_zero(dp[all_mask]);
    for (int pos = n - 1; pos >= 1; --pos) {
        out_path[pos] = cur;
        mask ^= (std::uint32_t{1} << cur);
        std::uint32_t cand = dp[mask] & adj32[cur];
        cur = std::countr_zero(cand);
    }
    out_path[0] = cur;
    return true;
}

bool posa_single_trial(
    const std::uint64_t* adj,
    int n,
    int start_v,
    const std::array<std::array<int, 64>, 64>* edge_penalty,
    std::mt19937_64& rng,
    bool randomize,
    std::vector<int>& out_path
) {
    const std::uint64_t all_mask = all_vertices_mask(n);
    out_path.clear();
    out_path.reserve(n);
    out_path.push_back(start_v);
    std::uint64_t visited = std::uint64_t{1} << start_v;

    auto extend_greedy = [&]() {
        while (static_cast<int>(out_path.size()) < n) {
            int curr = out_path.back();
            std::uint64_t cand = adj[curr] & ~visited;
            if (cand == 0ULL) {
                break;
            }
            int best_v = -1;
            std::uint64_t best_score = ~std::uint64_t{0};
            std::uint64_t unvisited_after_base = all_mask ^ visited;
            while (cand != 0ULL) {
                int nxt = std::countr_zero(cand);
                cand &= cand - 1ULL;
                std::uint64_t unvis_nxt = unvisited_after_base & ~(std::uint64_t{1} << nxt);
                int rem_deg = std::popcount(adj[nxt] & unvis_nxt);
                int pen = (edge_penalty != nullptr) ? (*edge_penalty)[curr][nxt] : 0;
                std::uint64_t jitter = randomize ? (rng() & 127ULL) : 0ULL;
                std::uint64_t score =
                    (static_cast<std::uint64_t>(rem_deg) << 18)
                    + (static_cast<std::uint64_t>(pen) << 9)
                    + jitter;
                if (score < best_score) {
                    best_score = score;
                    best_v = nxt;
                }
            }
            out_path.push_back(best_v);
            visited |= std::uint64_t{1} << best_v;
        }
    };

    extend_greedy();
    if (static_cast<int>(out_path.size()) == n) {
        return true;
    }

    const int max_rotations = 4 * n;
    std::array<int, 64> pivots{};
    for (int rot = 0; rot < max_rotations && static_cast<int>(out_path.size()) < n; ++rot) {
        const int L = static_cast<int>(out_path.size());
        // If left endpoint can extend directly, flip and extend.
        if ((adj[out_path.front()] & ~visited) != 0ULL) {
            std::reverse(out_path.begin(), out_path.end());
            extend_greedy();
            continue;
        }
        // Periodically reverse path to escape from the other endpoint.
        if (rot > 0 && (rot % 4 == 0)) {
            std::reverse(out_path.begin(), out_path.end());
        }

        const int end_v = out_path.back();
        int pcnt = 0;
        int ext_pivot = -1;
        for (int i = 0; i <= L - 3; ++i) {
            if (((adj[end_v] >> out_path[i]) & 1ULL) != 0ULL) {
                pivots[pcnt++] = i;
                if ((adj[out_path[i + 1]] & ~visited) != 0ULL) {
                    ext_pivot = i;
                }
            }
        }
        if (pcnt == 0) {
            std::reverse(out_path.begin(), out_path.end());
            const int other_end = out_path.back();
            for (int i = 0; i <= L - 3; ++i) {
                if (((adj[other_end] >> out_path[i]) & 1ULL) != 0ULL) {
                    pivots[pcnt++] = i;
                    if ((adj[out_path[i + 1]] & ~visited) != 0ULL) {
                        ext_pivot = i;
                    }
                }
            }
            if (pcnt == 0) {
                break;
            }
        }

        int chosen = (ext_pivot >= 0) ? ext_pivot : pivots[rng() % static_cast<std::uint64_t>(pcnt)];
        std::reverse(out_path.begin() + chosen + 1, out_path.end());
        extend_greedy();
    }

    return static_cast<int>(out_path.size()) == n;
}

std::vector<std::uint16_t> edge_signature(const std::vector<int>& path) {
    std::vector<std::uint16_t> sig;
    sig.reserve(path.size() > 0 ? path.size() - 1 : 0);
    for (std::size_t i = 0; i + 1 < path.size(); ++i) {
        int a = path[i];
        int b = path[i + 1];
        if (a > b) {
            std::swap(a, b);
        }
        sig.push_back(static_cast<std::uint16_t>((a << 6) | b));
    }
    std::sort(sig.begin(), sig.end());
    return sig;
}

}  // namespace

EvenEvalResult eval_even_excess_cpp(const std::uint64_t* adj, int n) {
    EvenEvalResult res{false, 0, 0, n + 1, n * n, -1};
    if (adj == nullptr || !is_valid_n(n)) {
        return res;
    }
    const std::uint64_t all_mask = all_vertices_mask(n);
    std::array<int, 64> degs{};
    for (int u = 0; u < n; ++u) {
        degs[u] = std::popcount(adj[u] & all_mask);
    }
    std::sort(degs.begin(), degs.begin() + n);
    res.d1 = degs[0];
    res.d2 = degs[1];

    int max_even = 0;
    int max_diam = 0;
    std::array<int, 64> even_counts{};

    for (int src = 0; src < n; ++src) {
        std::uint64_t visited = std::uint64_t{1} << src;
        std::uint64_t frontier = visited;
        int dist = 0;
        int even_cnt = 1;
        while (frontier != 0ULL) {
            std::uint64_t next_f = 0ULL;
            std::uint64_t f = frontier;
            while (f != 0ULL) {
                int u = std::countr_zero(f);
                f &= f - 1ULL;
                next_f |= adj[u] & all_mask & ~visited;
            }
            if (next_f == 0ULL) {
                break;
            }
            ++dist;
            visited |= next_f;
            if ((dist & 1) == 0) {
                even_cnt += std::popcount(next_f);
            }
            frontier = next_f;
        }
        if (visited != all_mask) {
            res.connected = false;
            res.max_even = n + 1;
            res.sum_excess = n * n;
            res.diam = -1;
            return res;
        }
        even_counts[src] = even_cnt;
        if (even_cnt > max_even) {
            max_even = even_cnt;
        }
        if (dist > max_diam) {
            max_diam = dist;
        }
    }

    int sum_excess = 0;
    const int rhs0 = res.d2 + 1;
    for (int u = 0; u < n; ++u) {
        if (even_counts[u] > rhs0) {
            sum_excess += (even_counts[u] - rhs0);
        }
    }

    res.connected = true;
    res.max_even = max_even;
    res.sum_excess = sum_excess;
    res.diam = max_diam;
    return res;
}

int count_posa_ham_successes(
    const std::uint64_t* adj,
    int n,
    int trials,
    std::uint64_t seed
) {
    if (adj == nullptr || !is_valid_n(n) || trials <= 0) {
        return 0;
    }
    const std::uint64_t all_mask = all_vertices_mask(n);
    std::array<int, 64> order{};
    std::iota(order.begin(), order.begin() + n, 0);
    std::sort(order.begin(), order.begin() + n, [&](int a, int b) {
        return std::popcount(adj[a] & all_mask) < std::popcount(adj[b] & all_mask);
    });

    std::mt19937_64 rng(seed);
    std::vector<int> path;
    int successes = 0;
    for (int t = 0; t < trials; ++t) {
        int start_v = (t < n) ? order[t] : static_cast<int>(rng() % static_cast<std::uint64_t>(n));
        if (posa_single_trial(adj, n, start_v, nullptr, rng, t > 0, path)) {
            ++successes;
        }
    }
    return successes;
}

bool exact_ham_path(const std::uint64_t* adj, int n, std::vector<int>& out_path) {
    if (adj == nullptr || !is_valid_n(n)) {
        out_path.clear();
        return false;
    }
    if (n <= 24) {
        return held_karp_exact(adj, n, out_path);
    }

    const std::uint64_t all_mask = all_vertices_mask(n);
    std::vector<int> starts(n);
    std::iota(starts.begin(), starts.end(), 0);
    std::sort(starts.begin(), starts.end(), [&](int a, int b) {
        return std::popcount(adj[a] & all_mask) < std::popcount(adj[b] & all_mask);
    });

    for (int s : starts) {
        out_path.clear();
        out_path.push_back(s);
        if (bnb_dfs(adj, all_mask, s, std::uint64_t{1} << s, out_path)) {
            return true;
        }
    }
    out_path.clear();
    return false;
}

}  // namespace wotw189

extern "C" {

int check_2connected_cut(
    const std::uint64_t* adj,
    int n,
    int* out_art,
    std::uint64_t* out_comp_a
) {
    if (adj == nullptr || n < 3 || n > 64) {
        if (out_art != nullptr) {
            *out_art = -1;
        }
        if (out_comp_a != nullptr) {
            *out_comp_a = 0ULL;
        }
        return 0;
    }
    const std::uint64_t all_mask = wotw189::all_vertices_mask(n);

    // 1. Connectivity check first
    std::uint64_t comp0 = wotw189::bfs_reachable(adj, all_mask, 0);
    if (comp0 != all_mask) {
        if (out_art != nullptr) {
            *out_art = -1;
        }
        if (out_comp_a != nullptr) {
            *out_comp_a = comp0;
        }
        return 0;
    }

    // 2. Tarjan articulation DFS
    std::array<int, 64> disc{};
    std::array<int, 64> low{};
    std::array<int, 64> parent{};
    disc.fill(-1);
    parent.fill(-1);
    int timer = 0;
    int root_children = 0;
    int found_art = -1;

    struct Frame {
        int u;
        std::uint64_t rem_nbrs;
    };
    std::vector<Frame> stack;
    stack.reserve(n);

    disc[0] = low[0] = timer++;
    stack.push_back({0, adj[0] & all_mask});

    while (!stack.empty()) {
        Frame& top = stack.back();
        int u = top.u;
        if (top.rem_nbrs != 0ULL) {
            int v = std::countr_zero(top.rem_nbrs);
            top.rem_nbrs &= top.rem_nbrs - 1ULL;
            if (disc[v] == -1) {
                parent[v] = u;
                if (u == 0) {
                    ++root_children;
                }
                disc[v] = low[v] = timer++;
                stack.push_back({v, adj[v] & all_mask});
            } else if (v != parent[u]) {
                if (disc[v] < low[u]) {
                    low[u] = disc[v];
                }
            }
        } else {
            int p = parent[u];
            stack.pop_back();
            if (p != -1) {
                if (low[u] < low[p]) {
                    low[p] = low[u];
                }
                if (p != 0 && low[u] >= disc[p] && found_art == -1) {
                    found_art = p;
                }
            }
        }
    }

    if (root_children >= 2) {
        found_art = 0;
    }

    if (found_art == -1) {
        if (out_art != nullptr) {
            *out_art = -1;
        }
        if (out_comp_a != nullptr) {
            *out_comp_a = all_mask;
        }
        return 1;
    }

    std::uint64_t allowed = all_mask ^ (std::uint64_t{1} << found_art);
    int start_a = std::countr_zero(allowed);
    std::uint64_t comp_a = wotw189::bfs_reachable(adj, allowed, start_a);
    if (out_art != nullptr) {
        *out_art = found_art;
    }
    if (out_comp_a != nullptr) {
        *out_comp_a = comp_a;
    }
    return 0;
}

int find_diverse_ham_paths(
    const std::uint64_t* adj,
    int n,
    int max_paths,
    int* out_paths
) {
    if (adj == nullptr || out_paths == nullptr || n < 2 || n > 64 || max_paths <= 0) {
        return 0;
    }

    const std::uint64_t all_mask = wotw189::all_vertices_mask(n);
    std::array<int, 64> deg_order{};
    std::iota(deg_order.begin(), deg_order.begin() + n, 0);
    std::sort(deg_order.begin(), deg_order.begin() + n, [&](int a, int b) {
        return std::popcount(adj[a] & all_mask) < std::popcount(adj[b] & all_mask);
    });

    std::array<std::array<int, 64>, 64> edge_penalty{};
    std::vector<std::vector<std::uint16_t>> seen_sigs;
    seen_sigs.reserve(static_cast<std::size_t>(max_paths));
    int collected = 0;

    auto try_record = [&](const std::vector<int>& p) -> bool {
        if (collected >= max_paths || static_cast<int>(p.size()) != n) {
            return false;
        }
        auto sig = wotw189::edge_signature(p);
        for (const auto& existing : seen_sigs) {
            if (existing == sig) {
                return false;
            }
        }
        seen_sigs.push_back(std::move(sig));
        int* dst = out_paths + collected * n;
        for (int i = 0; i < n; ++i) {
            dst[i] = p[i];
        }
        for (int i = 0; i + 1 < n; ++i) {
            ++edge_penalty[p[i]][p[i + 1]];
            ++edge_penalty[p[i + 1]][p[i]];
        }
        ++collected;
        return true;
    };

    std::mt19937_64 rng(0x9E3779B97F4A7C15ULL);
    std::vector<int> path;
    constexpr int kMaxRestarts = 64;

    for (int trial = 0; trial < kMaxRestarts && collected < max_paths; ++trial) {
        int start_v = (trial < n)
            ? deg_order[trial]
            : static_cast<int>(rng() % static_cast<std::uint64_t>(n));
        if (!wotw189::posa_single_trial(adj, n, start_v, &edge_penalty, rng, trial > 0, path)) {
            continue;
        }
        try_record(path);
        if (collected >= max_paths) {
            break;
        }

        // Check if path closes directly or via 1-step Posa rotation into a Hamiltonian cycle
        bool is_cycle = ((adj[path.back()] >> path.front()) & 1ULL) != 0ULL;
        if (!is_cycle && n >= 4) {
            for (int i = 1; i <= n - 3; ++i) {
                if ((((adj[path.back()] >> path[i]) & 1ULL) != 0ULL)
                    && (((adj[path[i + 1]] >> path.front()) & 1ULL) != 0ULL)) {
                    std::reverse(path.begin() + i + 1, path.end());
                    is_cycle = true;
                    break;
                }
            }
        }
        if (is_cycle) {
            std::vector<int> rot_path(n);
            for (int shift = 0; shift < n && collected < max_paths; ++shift) {
                for (int k = 0; k < n; ++k) {
                    rot_path[k] = path[(shift + k) % n];
                }
                try_record(rot_path);
            }
        }
    }

    if (collected > 0) {
        return collected;
    }

    // Stage 2: Exact fallback (Held-Karp for n <= 24, pruned B&B for n > 24)
    if (wotw189::exact_ham_path(adj, n, path)) {
        try_record(path);
        return collected;
    }
    return 0;
}

void eval_even_excess(
    const std::uint64_t* adj,
    int n,
    int* out_d1,
    int* out_d2,
    int* out_max_even,
    int* out_sum_excess,
    int* out_diam
) {
    wotw189::EvenEvalResult r = wotw189::eval_even_excess_cpp(adj, n);
    if (out_d1 != nullptr) {
        *out_d1 = r.d1;
    }
    if (out_d2 != nullptr) {
        *out_d2 = r.d2;
    }
    if (out_max_even != nullptr) {
        *out_max_even = r.max_even;
    }
    if (out_sum_excess != nullptr) {
        *out_sum_excess = r.sum_excess;
    }
    if (out_diam != nullptr) {
        *out_diam = r.diam;
    }
}

}  // extern "C"
