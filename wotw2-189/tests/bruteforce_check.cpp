#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

namespace {

bool is_2connected_bruteforce(int n, const std::array<std::uint8_t, 8>& adj) {
    const std::uint8_t all_mask = static_cast<std::uint8_t>((1U << n) - 1U);
    auto bfs_ok = [&](int excl) -> bool {
        int start = (excl == 0) ? 1 : 0;
        std::uint8_t seen = static_cast<std::uint8_t>(1U << start);
        std::uint8_t front = seen;
        while (front != 0U) {
            std::uint8_t nf = 0U;
            std::uint8_t f = front;
            while (f != 0U) {
                int u = std::countr_zero(f);
                f &= static_cast<std::uint8_t>(f - 1U);
                nf |= static_cast<std::uint8_t>(adj[u] & ~seen);
            }
            if (excl >= 0) {
                nf &= static_cast<std::uint8_t>(~(1U << excl));
            }
            seen |= nf;
            front = nf;
        }
        std::uint8_t target = (excl >= 0) ? static_cast<std::uint8_t>(all_mask ^ (1U << excl)) : all_mask;
        return seen == target;
    };
    if (!bfs_ok(-1)) {
        return false;
    }
    for (int v = 0; v < n; ++v) {
        if (!bfs_ok(v)) {
            return false;
        }
    }
    return true;
}

bool is_traceable_hk(int n, const std::array<std::uint8_t, 8>& adj) {
    const int all_mask = (1 << n) - 1;
    std::array<std::uint8_t, 128> dp{};
    for (int v = 0; v < n; ++v) {
        dp[1 << v] = static_cast<std::uint8_t>(1U << v);
    }
    for (int mask = 1; mask < all_mask; ++mask) {
        std::uint8_t ends = dp[mask];
        if (ends == 0U) {
            continue;
        }
        std::uint8_t reach = 0U;
        for (int u = 0; u < n; ++u) {
            if ((ends >> u) & 1U) {
                reach |= adj[u];
            }
        }
        reach &= static_cast<std::uint8_t>(all_mask ^ mask);
        for (int v = 0; v < n; ++v) {
            if ((reach >> v) & 1U) {
                dp[mask | (1 << v)] |= static_cast<std::uint8_t>(1U << v);
            }
        }
    }
    return dp[all_mask] != 0U;
}

std::uint32_t canonical_code(int n, const std::array<std::uint8_t, 8>& adj) {
    std::array<int, 8> perm{};
    std::iota(perm.begin(), perm.begin() + n, 0);
    std::uint32_t best = ~std::uint32_t{0};
    do {
        std::uint32_t code = 0U;
        int bit = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if ((adj[perm[i]] >> perm[j]) & 1U) {
                    code |= (std::uint32_t{1} << bit);
                }
                ++bit;
            }
        }
        if (code < best) {
            best = code;
        }
    } while (std::next_permutation(perm.begin(), perm.begin() + n));
    return best;
}

}  // namespace

int main() {
    for (int n : {5, 6, 7}) {
        std::vector<std::pair<int, int>> pairs;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                pairs.emplace_back(i, j);
            }
        }
        const int m_max = static_cast<int>(pairs.size());
        const std::uint32_t total_graphs = std::uint32_t{1} << m_max;

        // Per (D, slack, min_diam): sorted labeled feasible count, non-traceable count, canonical sets
        std::array<std::array<std::array<int, 2>, 3>, 8> deg_sorted_feas{};
        std::array<std::array<std::array<int, 2>, 3>, 8> deg_sorted_nt{};
        std::array<std::array<std::array<std::set<std::uint32_t>, 2>, 3>, 8> canon_feas{};
        std::array<std::array<std::array<std::set<std::uint32_t>, 2>, 3>, 8> canon_nt{};

        for (std::uint32_t g = 0; g < total_graphs; ++g) {
            if (std::popcount(g) < n) {
                continue;
            }
            std::array<std::uint8_t, 8> adj{};
            for (int k = 0; k < m_max; ++k) {
                if ((g >> k) & 1U) {
                    int u = pairs[k].first;
                    int v = pairs[k].second;
                    adj[u] |= static_cast<std::uint8_t>(1U << v);
                    adj[v] |= static_cast<std::uint8_t>(1U << u);
                }
            }

            // Quick min-deg >= 2 filter before expensive checks
            bool deg_sorted = true;
            int prev_deg = 0;
            std::array<int, 8> sdegs{};
            bool min_deg_ok = true;
            for (int v = 0; v < n; ++v) {
                int d = std::popcount(adj[v]);
                if (d < 2) {
                    min_deg_ok = false;
                    break;
                }
                if (v > 0 && d < prev_deg) {
                    deg_sorted = false;
                }
                prev_deg = d;
                sdegs[v] = d;
            }
            if (!min_deg_ok || !deg_sorted) {
                continue;
            }
            if (!is_2connected_bruteforce(n, adj)) {
                continue;
            }

            int d2 = sdegs[1];

            // Independent Floyd-Warshall APSP
            int dist[8][8];
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    dist[i][j] = (i == j) ? 0 : (((adj[i] >> j) & 1U) ? 1 : 99);
                }
            }
            for (int k = 0; k < n; ++k) {
                for (int i = 0; i < n; ++i) {
                    for (int j = 0; j < n; ++j) {
                        dist[i][j] = std::min(dist[i][j], dist[i][k] + dist[k][j]);
                    }
                }
            }

            int diam = 0;
            int max_even = 0;
            for (int i = 0; i < n; ++i) {
                int ev = 0;
                for (int j = 0; j < n; ++j) {
                    diam = std::max(diam, dist[i][j]);
                    if ((dist[i][j] & 1) == 0) {
                        ++ev;
                    }
                }
                max_even = std::max(max_even, ev);
            }
            if (diam < 2) {
                continue;
            }

            bool nt = !is_traceable_hk(n, adj);
            std::uint32_t ccode = 0;
            bool computed_canon = false;

            for (int s = 0; s <= 2; ++s) {
                if (max_even <= d2 + 1 + s) {
                    if (!computed_canon) {
                        ccode = canonical_code(n, adj);
                        computed_canon = true;
                    }
                    // diam >= 2 (index 0) and diam >= 3 (index 1)
                    ++deg_sorted_feas[d2][s][0];
                    canon_feas[d2][s][0].insert(ccode);
                    if (nt) {
                        ++deg_sorted_nt[d2][s][0];
                        canon_nt[d2][s][0].insert(ccode);
                    }
                    if (diam >= 3) {
                        ++deg_sorted_feas[d2][s][1];
                        canon_feas[d2][s][1].insert(ccode);
                        if (nt) {
                            ++deg_sorted_nt[d2][s][1];
                            canon_nt[d2][s][1].insert(ccode);
                        }
                    }
                }
            }
        }

        for (int D = 2; D < n; ++D) {
            for (int s = 0; s <= 2; ++s) {
                for (int di = 0; di <= 1; ++di) {
                    int min_d = di == 0 ? 2 : 3;
                    std::cout << n << " " << D << " " << s << " " << min_d << " "
                              << deg_sorted_feas[D][s][di] << " "
                              << deg_sorted_nt[D][s][di] << " "
                              << canon_feas[D][s][di].size() << " "
                              << canon_nt[D][s][di].size() << "\n";
                }
            }
        }
    }
    return 0;
}
