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
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <numeric>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <thread>
#include <unistd.h>
#include <unordered_set>
#include <vector>

namespace sgp {

constexpr int kNumGolfers = 35;
constexpr int kNumGroups = 8;
constexpr int kNumFourGroups = 5;
constexpr int kMaxRounds = 12;
constexpr int kFiveCap = 7;

constexpr std::array<int, kNumGroups> kGroupCaps = {4, 4, 4, 4, 4, 5, 5, 5};

struct XorShift64 {
    std::uint64_t state;

    explicit XorShift64(std::uint64_t seed)
        : state(seed != 0 ? seed : 0x9e3779b97f4a7c15ULL) {}

    std::uint64_t next_u64() {
        std::uint64_t x = state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        state = x;
        return x * 0x2545F4914F6CDD1DULL;
    }

    int next_int(int bound) {
        return static_cast<int>(next_u64() % static_cast<std::uint64_t>(bound));
    }

    std::uint32_t next_u32() {
        return static_cast<std::uint32_t>(next_u64() >> 32);
    }

    double next_unit() {
        return static_cast<double>(next_u64() >> 11) * (1.0 / 9007199254740992.0);
    }
};

int pick_random_bit(std::uint64_t mask, XorShift64& rng) {
    int cnt = std::popcount(mask);
    int idx = rng.next_int(cnt);
    while (idx > 0) {
        mask &= (mask - 1ULL);
        --idx;
    }
    return std::countr_zero(mask);
}

using ScheduleRounds = std::vector<std::array<std::vector<int>, kNumGroups>>;

struct SearchState {
    int num_rounds = 9;
    bool use_five_cap = true;

    std::array<std::array<std::uint64_t, kNumGroups>, kMaxRounds> group_mask{};
    std::array<std::array<std::uint8_t, kNumGolfers>, kMaxRounds> golfer_group{};
    std::array<std::array<std::uint8_t, kNumGolfers>, kNumGolfers> pair_cnt{};
    std::array<std::uint64_t, kNumGolfers> adj_ge1{};
    std::array<std::uint64_t, kNumGolfers> adj_ge2{};
    std::uint64_t global_colliding_mask = 0;
    std::array<std::uint8_t, kNumGolfers> five_cnt{};

    int total_collisions = 0;
    int cap_excess = 0;
    int bal_excess = 0;
    int energy = 0;

    static constexpr int cap_penalty_single(int five_c) {
        return (five_c > kFiveCap) ? (five_c - kFiveCap) : 0;
    }

    static constexpr int bal_penalty_single(int five_c) {
        if (five_c < 3) {
            return 3 - five_c;
        }
        if (five_c > 4) {
            return five_c - 4;
        }
        return 0;
    }

    static constexpr int cap_delta_single(int five_c, int d5) {
        return cap_penalty_single(five_c + d5) - cap_penalty_single(five_c);
    }

    static constexpr int bal_delta_single(int five_c, int d5) {
        return bal_penalty_single(five_c + d5) - bal_penalty_single(five_c);
    }

    bool is_solution() const {
        return total_collisions == 0 && (!use_five_cap || cap_excess == 0);
    }

    int hard_energy() const {
        return total_collisions * 10 + (use_five_cap ? cap_excess * 20 : 0);
    }

    explicit SearchState(int rounds)
        : num_rounds(rounds), use_five_cap(rounds >= 9) {}

    void recompute_metrics() {
        for (auto& row : pair_cnt) {
            row.fill(0);
        }
        adj_ge1.fill(0);
        adj_ge2.fill(0);
        five_cnt.fill(0);
        global_colliding_mask = 0;
        total_collisions = 0;
        cap_excess = 0;
        bal_excess = 0;

        for (int r = 0; r < num_rounds; ++r) {
            for (int m = 0; m < kNumGroups; ++m) {
                std::uint64_t mask = group_mask[r][m];
                std::uint64_t tmp = mask;
                std::array<int, 5> members{};
                int sz = 0;
                while (tmp != 0) {
                    int g = std::countr_zero(tmp);
                    tmp &= (tmp - 1ULL);
                    golfer_group[r][g] = static_cast<std::uint8_t>(m);
                    members[sz++] = g;
                    if (m >= kNumFourGroups) {
                        ++five_cnt[g];
                    }
                }
                for (int i = 0; i < sz; ++i) {
                    for (int j = i + 1; j < sz; ++j) {
                        update_pair(members[i], members[j], +1);
                    }
                }
            }
        }

        if (use_five_cap) {
            for (int g = 0; g < kNumGolfers; ++g) {
                cap_excess += cap_penalty_single(static_cast<int>(five_cnt[g]));
                bal_excess += bal_penalty_single(static_cast<int>(five_cnt[g]));
            }
        }
        update_energy();
    }

    bool verify_invariants() const {
        std::array<std::array<std::uint8_t, kNumGolfers>, kNumGolfers> ref_cnt{};
        std::array<std::uint8_t, kNumGolfers> ref_five{};
        int ref_coll = 0;
        int ref_cap = 0;
        int ref_bal = 0;

        for (int r = 0; r < num_rounds; ++r) {
            std::uint64_t seen = 0;
            for (int m = 0; m < kNumGroups; ++m) {
                std::uint64_t mask = group_mask[r][m];
                if (std::popcount(mask) != kGroupCaps[m]) {
                    return false;
                }
                if ((seen & mask) != 0) {
                    return false;
                }
                seen |= mask;
                std::uint64_t tmp = mask;
                std::array<int, 5> members{};
                int sz = 0;
                while (tmp != 0) {
                    int g = std::countr_zero(tmp);
                    tmp &= (tmp - 1ULL);
                    if (golfer_group[r][g] != m) {
                        return false;
                    }
                    members[sz++] = g;
                    if (m >= kNumFourGroups) {
                        ++ref_five[g];
                    }
                }
                for (int i = 0; i < sz; ++i) {
                    for (int j = i + 1; j < sz; ++j) {
                        int u = members[i];
                        int v = members[j];
                        ++ref_cnt[u][v];
                        ++ref_cnt[v][u];
                    }
                }
            }
            if (seen != ((1ULL << kNumGolfers) - 1ULL)) {
                return false;
            }
        }

        std::uint64_t ref_global_coll = 0;
        for (int u = 0; u < kNumGolfers; ++u) {
            if (five_cnt[u] != ref_five[u]) {
                return false;
            }
            if (use_five_cap) {
                ref_cap += cap_penalty_single(static_cast<int>(ref_five[u]));
                ref_bal += bal_penalty_single(static_cast<int>(ref_five[u]));
            }
            std::uint64_t ref_g1 = 0;
            std::uint64_t ref_g2 = 0;
            for (int v = 0; v < kNumGolfers; ++v) {
                if (pair_cnt[u][v] != ref_cnt[u][v]) {
                    return false;
                }
                if (ref_cnt[u][v] >= 1) {
                    ref_g1 |= (1ULL << v);
                }
                if (ref_cnt[u][v] >= 2) {
                    ref_g2 |= (1ULL << v);
                    if (u < v) {
                        ref_coll += static_cast<int>(ref_cnt[u][v] - 1);
                    }
                }
            }
            if (adj_ge1[u] != ref_g1 || adj_ge2[u] != ref_g2) {
                return false;
            }
            if (ref_g2 != 0) {
                ref_global_coll |= (1ULL << u);
            }
        }

        if (global_colliding_mask != ref_global_coll) {
            return false;
        }
        if (total_collisions != ref_coll || cap_excess != ref_cap || bal_excess != ref_bal) {
            return false;
        }
        int expected_e = ref_coll * 10 + (use_five_cap ? (ref_cap * 20 + ref_bal) : 0);
        return energy == expected_e;
    }

    void update_energy() {
        energy = total_collisions * 10 + (use_five_cap ? (cap_excess * 20 + bal_excess) : 0);
    }

    void adjust_five(int g, int d5) {
        if (d5 == 0) {
            return;
        }
        int old_c = static_cast<int>(five_cnt[g]);
        int new_c = old_c + d5;
        if (use_five_cap) {
            cap_excess += cap_penalty_single(new_c) - cap_penalty_single(old_c);
            bal_excess += bal_penalty_single(new_c) - bal_penalty_single(old_c);
        }
        five_cnt[g] = static_cast<std::uint8_t>(new_c);
    }

    void update_pair(int u, int v, int delta) {
        std::uint8_t c = pair_cnt[u][v];
        if (delta > 0) {
            if (c == 0) {
                adj_ge1[u] |= (1ULL << v);
                adj_ge1[v] |= (1ULL << u);
            } else {
                if (c == 1) {
                    adj_ge2[u] |= (1ULL << v);
                    adj_ge2[v] |= (1ULL << u);
                    global_colliding_mask |= (1ULL << u) | (1ULL << v);
                }
                ++total_collisions;
            }
            pair_cnt[u][v] = static_cast<std::uint8_t>(c + 1);
            pair_cnt[v][u] = static_cast<std::uint8_t>(c + 1);
        } else {
            if (c == 1) {
                adj_ge1[u] &= ~(1ULL << v);
                adj_ge1[v] &= ~(1ULL << u);
            } else {
                if (c == 2) {
                    adj_ge2[u] &= ~(1ULL << v);
                    adj_ge2[v] &= ~(1ULL << u);
                    if (adj_ge2[u] == 0) {
                        global_colliding_mask &= ~(1ULL << u);
                    }
                    if (adj_ge2[v] == 0) {
                        global_colliding_mask &= ~(1ULL << v);
                    }
                }
                --total_collisions;
            }
            pair_cnt[u][v] = static_cast<std::uint8_t>(c - 1);
            pair_cnt[v][u] = static_cast<std::uint8_t>(c - 1);
        }
    }

    int eval_swap(int r, int u, int a, int v, int b) const {
        std::uint64_t rem_a = group_mask[r][a] ^ (1ULL << u);
        std::uint64_t rem_b = group_mask[r][b] ^ (1ULL << v);
        int dc = std::popcount(rem_b & adj_ge1[u]) - std::popcount(rem_a & adj_ge2[u]) +
                 std::popcount(rem_a & adj_ge1[v]) - std::popcount(rem_b & adj_ge2[v]);
        int dcap = 0;
        int dbal = 0;
        if (use_five_cap) {
            int d5_u = ((b >= kNumFourGroups) ? 1 : 0) - ((a >= kNumFourGroups) ? 1 : 0);
            if (d5_u != 0) {
                dcap = cap_delta_single(five_cnt[u], d5_u) +
                       cap_delta_single(five_cnt[v], -d5_u);
                dbal = bal_delta_single(five_cnt[u], d5_u) +
                       bal_delta_single(five_cnt[v], -d5_u);
            }
        }
        return dc * 10 + (use_five_cap ? (dcap * 20 + dbal) : 0);
    }

    void apply_swap(int r, int u, int a, int v, int b) {
        std::uint64_t rem_a = group_mask[r][a] ^ (1ULL << u);
        std::uint64_t rem_b = group_mask[r][b] ^ (1ULL << v);

        std::uint64_t tmp = rem_a;
        while (tmp != 0) {
            int x = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            update_pair(u, x, -1);
            update_pair(v, x, +1);
        }
        tmp = rem_b;
        while (tmp != 0) {
            int y = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            update_pair(v, y, -1);
            update_pair(u, y, +1);
        }

        group_mask[r][a] = rem_a | (1ULL << v);
        group_mask[r][b] = rem_b | (1ULL << u);
        golfer_group[r][u] = static_cast<std::uint8_t>(b);
        golfer_group[r][v] = static_cast<std::uint8_t>(a);

        int d5_u = ((b >= kNumFourGroups) ? 1 : 0) - ((a >= kNumFourGroups) ? 1 : 0);
        if (d5_u != 0) {
            adjust_five(u, d5_u);
            adjust_five(v, -d5_u);
        }
        update_energy();
    }

    int eval_cycle3(int r, int u, int a, int v, int b, int w, int c) const {
        std::uint64_t rem_a = group_mask[r][a] ^ (1ULL << u);
        std::uint64_t rem_b = group_mask[r][b] ^ (1ULL << v);
        std::uint64_t rem_c = group_mask[r][c] ^ (1ULL << w);

        int dc = std::popcount(rem_b & adj_ge1[u]) - std::popcount(rem_a & adj_ge2[u]) +
                 std::popcount(rem_c & adj_ge1[v]) - std::popcount(rem_b & adj_ge2[v]) +
                 std::popcount(rem_a & adj_ge1[w]) - std::popcount(rem_c & adj_ge2[w]);

        int dcap = 0;
        int dbal = 0;
        if (use_five_cap) {
            int in_a = (a >= kNumFourGroups) ? 1 : 0;
            int in_b = (b >= kNumFourGroups) ? 1 : 0;
            int in_c = (c >= kNumFourGroups) ? 1 : 0;
            dcap = cap_delta_single(five_cnt[u], in_b - in_a) +
                   cap_delta_single(five_cnt[v], in_c - in_b) +
                   cap_delta_single(five_cnt[w], in_a - in_c);
            dbal = bal_delta_single(five_cnt[u], in_b - in_a) +
                   bal_delta_single(five_cnt[v], in_c - in_b) +
                   bal_delta_single(five_cnt[w], in_a - in_c);
        }
        return dc * 10 + (use_five_cap ? (dcap * 20 + dbal) : 0);
    }

    void apply_cycle3(int r, int u, int a, int v, int b, int w, int c) {
        std::uint64_t rem_a = group_mask[r][a] ^ (1ULL << u);
        std::uint64_t rem_b = group_mask[r][b] ^ (1ULL << v);
        std::uint64_t rem_c = group_mask[r][c] ^ (1ULL << w);

        std::uint64_t tmp = rem_a;
        while (tmp != 0) {
            int x = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            update_pair(u, x, -1);
            update_pair(w, x, +1);
        }
        tmp = rem_b;
        while (tmp != 0) {
            int y = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            update_pair(v, y, -1);
            update_pair(u, y, +1);
        }
        tmp = rem_c;
        while (tmp != 0) {
            int z = std::countr_zero(tmp);
            tmp &= (tmp - 1ULL);
            update_pair(w, z, -1);
            update_pair(v, z, +1);
        }

        group_mask[r][a] = rem_a | (1ULL << w);
        group_mask[r][b] = rem_b | (1ULL << u);
        group_mask[r][c] = rem_c | (1ULL << v);
        golfer_group[r][u] = static_cast<std::uint8_t>(b);
        golfer_group[r][v] = static_cast<std::uint8_t>(c);
        golfer_group[r][w] = static_cast<std::uint8_t>(a);

        int in_a = (a >= kNumFourGroups) ? 1 : 0;
        int in_b = (b >= kNumFourGroups) ? 1 : 0;
        int in_c = (c >= kNumFourGroups) ? 1 : 0;

        adjust_five(u, in_b - in_a);
        adjust_five(v, in_c - in_b);
        adjust_five(w, in_a - in_c);
        update_energy();
    }

    void clear_round(int r) {
        for (int m = 0; m < kNumGroups; ++m) {
            std::uint64_t mask = group_mask[r][m];
            std::array<int, 5> members{};
            int sz = 0;
            std::uint64_t tmp = mask;
            while (tmp != 0) {
                int g = std::countr_zero(tmp);
                tmp &= (tmp - 1ULL);
                members[sz++] = g;
                if (m >= kNumFourGroups) {
                    adjust_five(g, -1);
                }
            }
            for (int i = 0; i < sz; ++i) {
                for (int j = i + 1; j < sz; ++j) {
                    update_pair(members[i], members[j], -1);
                }
            }
            group_mask[r][m] = 0;
        }
        update_energy();
    }

    void polish_round(int r) {
        for (int pass = 0; pass < 2; ++pass) {
            bool improved = false;
            for (int u = 0; u < kNumGolfers; ++u) {
                int a = golfer_group[r][u];
                if ((group_mask[r][a] & adj_ge2[u]) == 0 &&
                    !(use_five_cap && five_cnt[u] > kFiveCap && a >= kNumFourGroups)) {
                    continue;
                }
                int best_v = -1;
                int best_delta = 0;
                for (int b = 0; b < kNumGroups; ++b) {
                    if (b == a) {
                        continue;
                    }
                    std::uint64_t tmp = group_mask[r][b];
                    while (tmp != 0) {
                        int v = std::countr_zero(tmp);
                        tmp &= (tmp - 1ULL);
                        int d = eval_swap(r, u, a, v, b);
                        if (d < best_delta) {
                            best_delta = d;
                            best_v = v;
                        }
                    }
                }
                if (best_v >= 0) {
                    apply_swap(r, u, a, best_v, golfer_group[r][best_v]);
                    improved = true;
                }
            }
            if (!improved) {
                break;
            }
        }
    }

    void greedy_fill_rounds(const int* target_rounds, int num_target, XorShift64& rng) {
        struct FillSlot {
            int slot;
            int g;
            int prio;
        };
        std::array<FillSlot, 2 * kNumGolfers> items{};
        int total_items = num_target * kNumGolfers;
        int idx = 0;
        for (int s = 0; s < num_target; ++s) {
            for (int g = 0; g < kNumGolfers; ++g) {
                int p = std::popcount(adj_ge1[g]) * 4 + rng.next_int(8);
                if (use_five_cap && five_cnt[g] >= kFiveCap) {
                    p += 1000;
                } else if (use_five_cap && five_cnt[g] >= kFiveCap - 1) {
                    p += 200;
                }
                items[idx++] = {s, g, p};
            }
        }
        for (int i = total_items - 1; i > 0; --i) {
            std::swap(items[i], items[rng.next_int(i + 1)]);
        }
        std::sort(items.begin(), items.begin() + total_items,
                  [](const FillSlot& a, const FillSlot& b) { return a.prio > b.prio; });

        std::array<std::array<int, kNumGroups>, 2> sizes{};
        for (int i = 0; i < total_items; ++i) {
            int s = items[i].slot;
            int rr = target_rounds[s];
            int g = items[i].g;

            int best_m = -1;
            int best_score = std::numeric_limits<int>::max();
            int ties = 0;
            for (int m = 0; m < kNumGroups; ++m) {
                if (sizes[s][m] >= kGroupCaps[m]) {
                    continue;
                }
                int new_coll = std::popcount(group_mask[rr][m] & adj_ge1[g]);
                int score = new_coll * 100;
                if (m >= kNumFourGroups) {
                    if (use_five_cap && five_cnt[g] >= kFiveCap) {
                        score += 1500;
                    } else if (use_five_cap) {
                        if (five_cnt[g] < 3) {
                            score -= 10;
                        } else if (five_cnt[g] >= 4) {
                            score += 10 + static_cast<int>(five_cnt[g]) * 3;
                        }
                    } else {
                        score += static_cast<int>(five_cnt[g]);
                    }
                }
                if (score < best_score) {
                    best_score = score;
                    best_m = m;
                    ties = 1;
                } else if (score == best_score) {
                    ++ties;
                    if (rng.next_int(ties) == 0) {
                        best_m = m;
                    }
                }
            }
            std::uint64_t tmp = group_mask[rr][best_m];
            while (tmp != 0) {
                int x = std::countr_zero(tmp);
                tmp &= (tmp - 1ULL);
                update_pair(g, x, +1);
            }
            group_mask[rr][best_m] |= (1ULL << g);
            golfer_group[rr][g] = static_cast<std::uint8_t>(best_m);
            ++sizes[s][best_m];
            if (best_m >= kNumFourGroups) {
                adjust_five(g, +1);
            }
        }
        update_energy();

        for (int pass = 0; pass < num_target; ++pass) {
            for (int s = 0; s < num_target; ++s) {
                polish_round(target_rounds[s]);
            }
        }
    }

    void greedy_build_round(int r, XorShift64& rng) {
        greedy_fill_rounds(&r, 1, rng);
    }

    int worst_colliding_round(XorShift64& rng) const {
        int best_r = rng.next_int(num_rounds);
        int best_score = -1;
        int ties = 0;
        for (int r = 0; r < num_rounds; ++r) {
            int coll = 0;
            int over_cap = 0;
            for (int m = 0; m < kNumGroups; ++m) {
                std::uint64_t mask = group_mask[r][m];
                std::uint64_t tmp = mask;
                while (tmp != 0) {
                    int g = std::countr_zero(tmp);
                    tmp &= (tmp - 1ULL);
                    coll += std::popcount(mask & adj_ge2[g]);
                    if (use_five_cap && m >= kNumFourGroups && five_cnt[g] > kFiveCap) {
                        ++over_cap;
                    }
                }
            }
            int score = (coll / 2) * 10 + over_cap * 20;
            if (score > best_score) {
                best_score = score;
                best_r = r;
                ties = 1;
            } else if (score == best_score) {
                ++ties;
                if (rng.next_int(ties) == 0) {
                    best_r = r;
                }
            }
        }
        return best_r;
    }

    void ruin_and_recreate(XorShift64& rng) {
        if (num_rounds >= 2 && rng.next_int(100) < 30) {
            int r1 = worst_colliding_round(rng);
            int r2 = rng.next_int(num_rounds - 1);
            if (r2 >= r1) {
                ++r2;
            }
            clear_round(r1);
            clear_round(r2);
            std::array<int, 2> both = {r1, r2};
            greedy_fill_rounds(both.data(), 2, rng);
            return;
        }
        int r = (rng.next_int(100) < 70) ? worst_colliding_round(rng)
                                         : rng.next_int(num_rounds);
        clear_round(r);
        greedy_build_round(r, rng);
    }

    bool pick_colliding_round_golfer(XorShift64& rng, int& out_r, int& out_u) const {
        if (global_colliding_mask != 0) {
            int u = pick_random_bit(global_colliding_mask, rng);
            std::array<int, kMaxRounds> cand_rounds{};
            int cnt = 0;
            for (int r = 0; r < num_rounds; ++r) {
                int a = golfer_group[r][u];
                if ((group_mask[r][a] & adj_ge2[u]) != 0) {
                    cand_rounds[cnt++] = r;
                }
            }
            if (cnt > 0) {
                out_r = cand_rounds[rng.next_int(cnt)];
                out_u = u;
                return true;
            }
        }
        if (use_five_cap && cap_excess > 0) {
            std::array<int, kNumGolfers> over{};
            int ocnt = 0;
            for (int g = 0; g < kNumGolfers; ++g) {
                if (five_cnt[g] > kFiveCap) {
                    over[ocnt++] = g;
                }
            }
            if (ocnt > 0) {
                int u = over[rng.next_int(ocnt)];
                std::array<int, kMaxRounds> cand_rounds{};
                int cnt = 0;
                for (int r = 0; r < num_rounds; ++r) {
                    if (golfer_group[r][u] >= kNumFourGroups) {
                        cand_rounds[cnt++] = r;
                    }
                }
                if (cnt > 0) {
                    out_r = cand_rounds[rng.next_int(cnt)];
                    out_u = u;
                    return true;
                }
            }
        }
        out_r = rng.next_int(num_rounds);
        out_u = rng.next_int(kNumGolfers);
        return false;
    }

    void init_balanced_random(XorShift64& rng) {
        for (int r = 0; r < num_rounds; ++r) {
            group_mask[r].fill(0);
        }
        std::array<int, kNumGolfers> need{};
        int total_five = 15 * num_rounds;
        int base = total_five / kNumGolfers;
        int rem = total_five % kNumGolfers;
        std::array<int, kNumGolfers> ids{};
        std::iota(ids.begin(), ids.end(), 0);
        for (int i = kNumGolfers - 1; i > 0; --i) {
            std::swap(ids[i], ids[rng.next_int(i + 1)]);
        }
        for (int i = 0; i < kNumGolfers; ++i) {
            need[ids[i]] = base + (i < rem ? 1 : 0);
        }

        for (int r = 0; r < num_rounds; ++r) {
            std::array<int, kNumGolfers> order{};
            std::iota(order.begin(), order.end(), 0);
            for (int i = kNumGolfers - 1; i > 0; --i) {
                std::swap(order[i], order[rng.next_int(i + 1)]);
            }
            std::stable_sort(order.begin(), order.end(), [&need](int a, int b) {
                return need[a] > need[b];
            });

            std::array<int, 15> fives{};
            std::array<int, 20> fours{};
            for (int i = 0; i < 15; ++i) {
                fives[i] = order[i];
                --need[order[i]];
            }
            for (int i = 0; i < 20; ++i) {
                fours[i] = order[15 + i];
            }
            for (int i = 14; i > 0; --i) {
                std::swap(fives[i], fives[rng.next_int(i + 1)]);
            }
            for (int i = 19; i > 0; --i) {
                std::swap(fours[i], fours[rng.next_int(i + 1)]);
            }
            for (int m = 0; m < kNumFourGroups; ++m) {
                std::uint64_t mask = 0;
                for (int k = 0; k < 4; ++k) {
                    mask |= (1ULL << fours[m * 4 + k]);
                }
                group_mask[r][m] = mask;
            }
            for (int m = 0; m < 3; ++m) {
                std::uint64_t mask = 0;
                for (int k = 0; k < 5; ++k) {
                    mask |= (1ULL << fives[m * 5 + k]);
                }
                group_mask[r][kNumFourGroups + m] = mask;
            }
        }
        recompute_metrics();
    }

    void init_algebraic_z7(XorShift64& rng) {
        for (int r = 0; r < num_rounds; ++r) {
            group_mask[r].fill(0);
        }
        std::array<int, kNumGolfers> perm{};
        std::iota(perm.begin(), perm.end(), 0);
        for (int i = kNumGolfers - 1; i > 0; --i) {
            std::swap(perm[i], perm[rng.next_int(i + 1)]);
        }

        std::array<int, 5> col_perm = {0, 1, 2, 3, 4};
        for (int i = 4; i > 0; --i) {
            std::swap(col_perm[i], col_perm[rng.next_int(i + 1)]);
        }
        std::array<int, 7> row_perm = {0, 1, 2, 3, 4, 5, 6};
        for (int i = 6; i > 0; --i) {
            std::swap(row_perm[i], row_perm[rng.next_int(i + 1)]);
        }

        int alg_rounds = std::min(num_rounds, 7);
        std::array<int, 7> round_order = {0, 1, 2, 3, 4, 5, 6};
        for (int i = alg_rounds - 1; i > 0; --i) {
            std::swap(round_order[i], round_order[rng.next_int(i + 1)]);
        }

        for (int idx = 0; idx < alg_rounds; ++idx) {
            int r = round_order[idx];
            int slope = idx;
            std::array<std::uint64_t, 7> lines{};
            std::array<int, 7> row_to_line{};
            int target_col = col_perm[idx / 2];

            for (int k = 0; k < 7; ++k) {
                std::uint64_t m = 0;
                for (int c = 0; c < 5; ++c) {
                    int row = (k + slope * c) % 7;
                    int golfer = perm[5 * row_perm[row] + c];
                    m |= (1ULL << golfer);
                    if (c == target_col) {
                        row_to_line[row] = k;
                    }
                }
                lines[k] = m;
            }

            std::array<int, 4> extract_rows{};
            if (idx % 2 == 0) {
                extract_rows = {0, 1, 2, 3};
            } else {
                extract_rows = {0, 4, 5, 6};
            }

            std::array<bool, 7> hit{};
            std::uint64_t new_four = 0;
            int four_idx = 0;
            for (int er : extract_rows) {
                int line_k = row_to_line[er];
                int g = perm[5 * row_perm[er] + target_col];
                lines[line_k] &= ~(1ULL << g);
                new_four |= (1ULL << g);
                group_mask[r][four_idx++] = lines[line_k];
                hit[line_k] = true;
            }
            group_mask[r][four_idx] = new_four;
            int five_idx = kNumFourGroups;
            for (int k = 0; k < 7; ++k) {
                if (!hit[k]) {
                    group_mask[r][five_idx++] = lines[k];
                }
            }
        }

        if (num_rounds <= 7) {
            recompute_metrics();
            return;
        }

        int saved_rounds = num_rounds;
        num_rounds = 7;
        recompute_metrics();
        num_rounds = saved_rounds;

        for (int r = 7; r < num_rounds; ++r) {
            greedy_build_round(r, rng);
        }
    }

    ScheduleRounds to_sorted_schedule() const {
        ScheduleRounds sched(num_rounds);
        for (int r = 0; r < num_rounds; ++r) {
            std::array<std::vector<int>, kNumGroups> groups;
            for (int m = 0; m < kNumGroups; ++m) {
                std::uint64_t tmp = group_mask[r][m];
                while (tmp != 0) {
                    int g = std::countr_zero(tmp);
                    tmp &= (tmp - 1ULL);
                    groups[m].push_back(g);
                }
                std::sort(groups[m].begin(), groups[m].end());
            }
            std::sort(groups.begin(), groups.end(), [](const auto& a, const auto& b) {
                if (a.size() != b.size()) {
                    return a.size() < b.size();
                }
                return a < b;
            });
            sched[r] = std::move(groups);
        }
        return sched;
    }
};

std::string schedule_to_json(const ScheduleRounds& sched) {
    std::ostringstream oss;
    oss << "[\n";
    for (std::size_t r = 0; r < sched.size(); ++r) {
        oss << "  [";
        for (int m = 0; m < kNumGroups; ++m) {
            if (m > 0) {
                oss << ", ";
            }
            oss << "[";
            for (std::size_t k = 0; k < sched[r][m].size(); ++k) {
                if (k > 0) {
                    oss << ", ";
                }
                oss << sched[r][m][k];
            }
            oss << "]";
        }
        oss << "]";
        if (r + 1 < sched.size()) {
            oss << ",";
        }
        oss << "\n";
    }
    oss << "]\n";
    return oss.str();
}

bool write_file_atomic(const std::filesystem::path& target, const std::string& content) {
    std::filesystem::path parent = target.parent_path();
    if (!parent.empty()) {
        std::error_code ec;
        std::filesystem::create_directories(parent, ec);
    }
    std::filesystem::path tmp = parent / (".tmp_" + target.filename().string() + "_" +
                                          std::to_string(::getpid()));
    {
        std::ofstream ofs(tmp, std::ios::binary | std::ios::trunc);
        if (!ofs) {
            return false;
        }
        ofs.write(content.data(), static_cast<std::streamsize>(content.size()));
        ofs.flush();
        if (!ofs) {
            return false;
        }
    }
    std::error_code ec;
    std::filesystem::rename(tmp, target, ec);
    if (ec) {
        std::filesystem::remove(tmp, ec);
        return false;
    }
    return true;
}

bool run_verifier_subprocess(const std::filesystem::path& verifier_path,
                             const std::filesystem::path& json_path,
                             int expected_rounds) {
    std::string rounds_str = std::to_string(expected_rounds);
    std::string py_cmd = "python3";
    std::string v_str = verifier_path.string();
    std::string j_str = json_path.string();
    std::string flag = "--expected-rounds";

    pid_t pid = ::fork();
    if (pid < 0) {
        return false;
    }
    if (pid == 0) {
        std::array<char*, 6> argv = {
            py_cmd.data(),
            v_str.data(),
            j_str.data(),
            flag.data(),
            rounds_str.data(),
            nullptr,
        };
        ::execvp("python3", argv.data());
        ::_exit(127);
    }
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return false;
        }
    }
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

struct PrefixExportRecord {
    int k;
    int max_five;
    int min_five;
    int slack_sum;
    std::uint64_t hash;
    std::string json_line;
};

std::uint64_t splitmix64(std::uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

std::uint64_t canonical_round_hash(const SearchState& st, int r) {
    std::array<std::uint64_t, kNumGroups> sorted_masks = st.group_mask[r];
    std::sort(sorted_masks.begin(), sorted_masks.begin() + kNumFourGroups);
    std::sort(sorted_masks.begin() + kNumFourGroups, sorted_masks.end());
    std::uint64_t h = 0;
    for (int m = 0; m < kNumGroups; ++m) {
        std::uint64_t role_tag = (m < kNumFourGroups)
                                     ? 0x1111111111111111ULL
                                     : 0x2222222222222222ULL;
        h ^= splitmix64(sorted_masks[m] ^ role_tag ^
                        (static_cast<std::uint64_t>(m) * 0x9e3779b97f4a7c15ULL));
    }
    return h ^ 0x243f6a8885a308d3ULL;
}

std::vector<PrefixExportRecord> extract_valid_prefixes_r9(const SearchState& st) {
    std::vector<PrefixExportRecord> out;
    if (st.num_rounds != 9) {
        return out;
    }

    std::array<std::uint16_t, 9> conflict{};
    std::array<std::array<std::uint16_t, kNumGolfers>, kNumGolfers> pair_rounds{};
    for (int r = 0; r < 9; ++r) {
        for (int m = 0; m < kNumGroups; ++m) {
            std::uint64_t tmp = st.group_mask[r][m];
            std::array<int, 5> mem{};
            int sz = 0;
            while (tmp != 0) {
                int g = std::countr_zero(tmp);
                tmp &= (tmp - 1ULL);
                mem[sz++] = g;
            }
            for (int i = 0; i < sz; ++i) {
                for (int j = i + 1; j < sz; ++j) {
                    int u = mem[i];
                    int v = mem[j];
                    std::uint16_t prev = pair_rounds[u][v];
                    if (prev != 0) {
                        conflict[r] |= prev;
                        std::uint16_t pm = prev;
                        while (pm != 0) {
                            int r2 = std::countr_zero(pm);
                            pm &= static_cast<std::uint16_t>(pm - 1);
                            conflict[r2] |= static_cast<std::uint16_t>(1U << r);
                        }
                    }
                    pair_rounds[u][v] |= static_cast<std::uint16_t>(1U << r);
                    pair_rounds[v][u] = pair_rounds[u][v];
                }
            }
        }
    }

    std::array<std::uint64_t, 9> r_hashes{};
    for (int r = 0; r < 9; ++r) {
        r_hashes[r] = canonical_round_hash(st, r);
    }

    struct SubsetCand {
        int k;
        int max_five;
        int min_five;
        int slack_sum;
        std::uint16_t mask;
    };
    std::vector<SubsetCand> cands;

    for (std::uint16_t mask = 1; mask < 512; ++mask) {
        int k = std::popcount(mask);
        if (k < 6 || k > 8) {
            continue;
        }
        bool ok = true;
        for (int r = 0; r < 9; ++r) {
            if ((mask & (1U << r)) != 0 && (conflict[r] & mask) != 0) {
                ok = false;
                break;
            }
        }
        if (!ok) {
            continue;
        }
        bool is_maximal = true;
        for (int r = 0; r < 9; ++r) {
            if ((mask & (1U << r)) == 0 && (conflict[r] & mask) == 0) {
                is_maximal = false;
                break;
            }
        }
        if (!is_maximal) {
            continue;
        }
        std::array<int, kNumGolfers> b_sub{};
        for (int r = 0; r < 9; ++r) {
            if ((mask & (1U << r)) == 0) {
                continue;
            }
            for (int m = kNumFourGroups; m < kNumGroups; ++m) {
                std::uint64_t tmp = st.group_mask[r][m];
                while (tmp != 0) {
                    int g = std::countr_zero(tmp);
                    tmp &= (tmp - 1ULL);
                    ++b_sub[g];
                }
            }
        }
        int rem = 9 - k;
        int max_b = 0;
        int min_b = 9;
        int slack_sum = 0;
        for (int g = 0; g < kNumGolfers; ++g) {
            max_b = std::max(max_b, b_sub[g]);
            min_b = std::min(min_b, b_sub[g]);
            slack_sum += std::min(rem, kFiveCap - b_sub[g]);
        }
        if (max_b > kFiveCap || slack_sum < 15 * rem) {
            continue;
        }
        cands.push_back({k, max_b, min_b, slack_sum, mask});
    }

    if (cands.empty()) {
        return out;
    }

    std::sort(cands.begin(), cands.end(), [](const SubsetCand& a, const SubsetCand& b) {
        if (a.k != b.k) {
            return a.k > b.k;
        }
        if (a.max_five != b.max_five) {
            return a.max_five < b.max_five;
        }
        return a.slack_sum > b.slack_sum;
    });

    auto emit_subset = [&](const SubsetCand& cand) {
        std::array<std::array<std::vector<int>, kNumGroups>, 9> rounds_buf{};
        int r_out_cnt = 0;
        std::uint64_t combined_hash = 0;
        for (int r = 0; r < 9; ++r) {
            if ((cand.mask & (1U << r)) == 0) {
                continue;
            }
            combined_hash ^= splitmix64(r_hashes[r]);
            std::array<std::vector<int>, kNumGroups> grp;
            for (int m = 0; m < kNumGroups; ++m) {
                std::uint64_t tmp = st.group_mask[r][m];
                while (tmp != 0) {
                    int g = std::countr_zero(tmp);
                    tmp &= (tmp - 1ULL);
                    grp[m].push_back(g);
                }
                std::sort(grp[m].begin(), grp[m].end());
            }
            std::sort(grp.begin(), grp.end(), [](const auto& x, const auto& y) {
                if (x.size() != y.size()) {
                    return x.size() < y.size();
                }
                return x < y;
            });
            rounds_buf[r_out_cnt++] = std::move(grp);
        }

        std::ostringstream oss;
        oss << "{\"k\":" << cand.k
            << ",\"target_rounds\":9"
            << ",\"source_collisions\":" << st.total_collisions
            << ",\"max_five_groups\":" << cand.max_five
            << ",\"min_five_groups\":" << cand.min_five
            << ",\"slack_sum\":" << cand.slack_sum
            << ",\"hash\":\"" << std::hex << combined_hash << std::dec << "\""
            << ",\"rounds\":[";
        for (int r = 0; r < r_out_cnt; ++r) {
            if (r > 0) {
                oss << ",";
            }
            oss << "[";
            for (int m = 0; m < kNumGroups; ++m) {
                if (m > 0) {
                    oss << ",";
                }
                oss << "[";
                for (std::size_t j = 0; j < rounds_buf[r][m].size(); ++j) {
                    if (j > 0) {
                        oss << ",";
                    }
                    oss << rounds_buf[r][m][j];
                }
                oss << "]";
            }
            oss << "]";
        }
        oss << "]}\n";
        out.push_back({cand.k, cand.max_five, cand.min_five, cand.slack_sum,
                       combined_hash, oss.str()});
    };

    for (const auto& c : cands) {
        emit_subset(c);
    }
    return out;
}

struct Config {
    int rounds = 9;
    int threads = 8;
    double time_limit_sec = 60.0;
    std::uint64_t seed = 0;
    std::string out_path;
    std::string export_prefixes_path;
    std::string verifier_path = "verifier/verify_sgp.py";
    bool verify_invariants_mode = false;
    bool verbose = false;
    bool allow_z8 = true;
};

struct SharedCoordinator {
    static constexpr std::uint64_t kMaxExportedPrefixes = 2000ULL;

    std::mutex best_mutex;
    std::mutex export_mutex;
    std::atomic<bool> stop_flag{false};
    std::atomic<bool> found_zero{false};

    int global_best_hard_energy = std::numeric_limits<int>::max();
    int global_best_energy = std::numeric_limits<int>::max();
    int global_best_collisions = std::numeric_limits<int>::max();
    int global_best_cap_excess = std::numeric_limits<int>::max();
    ScheduleRounds global_best_schedule;

    std::unordered_set<std::uint64_t> exported_hashes;
    std::ofstream prefix_ofs;
    std::array<std::uint64_t, 10> prefix_counts{};
    std::atomic<std::uint64_t> total_prefixes_exported{0};

    std::atomic<std::uint64_t> total_moves{0};
};

void try_record_global_best(const SearchState& st,
                            const Config& cfg,
                            SharedCoordinator& coord,
                            int tid = -1) {
    std::lock_guard<std::mutex> lock(coord.best_mutex);
    int h_e = st.hard_energy();
    if (h_e < coord.global_best_hard_energy ||
        (h_e == coord.global_best_hard_energy && st.energy < coord.global_best_energy)) {
        coord.global_best_hard_energy = h_e;
        coord.global_best_energy = st.energy;
        coord.global_best_collisions = st.total_collisions;
        coord.global_best_cap_excess = st.cap_excess;
        coord.global_best_schedule = st.to_sorted_schedule();
        if (cfg.verbose) {
            std::cout << "[BEST tid=" << tid << "] coll=" << st.total_collisions
                      << " cap_excess=" << st.cap_excess
                      << " bal_excess=" << st.bal_excess
                      << " E=" << st.energy << "\n";
        }
    }

    if (st.is_solution() && !coord.found_zero.load()) {
        if (!st.verify_invariants()) {
            std::cerr << "[ERROR] Internal invariant verification failed at E==0!\n";
            return;
        }
        ScheduleRounds sched = st.to_sorted_schedule();
        std::string json_text = schedule_to_json(sched);

        if (cfg.rounds >= 8) {
            std::filesystem::create_directories("results");
            std::filesystem::path tmp_path =
                std::filesystem::path("results") /
                (".tmp_verify_r" + std::to_string(cfg.rounds) + "_" +
                 std::to_string(::getpid()) + ".json");
            {
                std::ofstream ofs(tmp_path, std::ios::binary | std::ios::trunc);
                ofs.write(json_text.data(), static_cast<std::streamsize>(json_text.size()));
            }
            bool verified = run_verifier_subprocess(cfg.verifier_path, tmp_path, cfg.rounds);
            if (!verified) {
                std::cerr << "[ERROR] Subprocess verifier rejected candidate R="
                          << cfg.rounds << " schedule!\n";
                std::error_code ec;
                std::filesystem::remove(tmp_path, ec);
                return;
            }
            std::filesystem::path best_target =
                std::filesystem::path("results") /
                ("BEST_SCHEDULE_R" + std::to_string(cfg.rounds) + ".json");
            std::error_code ec;
            std::filesystem::rename(tmp_path, best_target, ec);
            if (ec) {
                write_file_atomic(best_target, json_text);
                std::filesystem::remove(tmp_path, ec);
            }
            std::cout << "[VERIFIED] Saved 0-collision R=" << cfg.rounds
                      << " schedule to " << best_target.string() << "\n";
        }
        if (!cfg.out_path.empty()) {
            write_file_atomic(cfg.out_path, json_text);
        }
        coord.found_zero.store(true);
        coord.stop_flag.store(true);
    }
}

void maybe_export_prefixes(const SearchState& st,
                           const Config& cfg,
                           SharedCoordinator& coord) {
    if (cfg.rounds != 9 || cfg.export_prefixes_path.empty()) {
        return;
    }
    if (coord.total_prefixes_exported.load(std::memory_order_relaxed) >=
        SharedCoordinator::kMaxExportedPrefixes) {
        return;
    }
    auto recs = extract_valid_prefixes_r9(st);
    if (recs.empty()) {
        return;
    }
    std::lock_guard<std::mutex> lock(coord.export_mutex);
    if (!coord.prefix_ofs.is_open()) {
        return;
    }
    for (const auto& rec : recs) {
        if (coord.total_prefixes_exported.load(std::memory_order_relaxed) >=
            SharedCoordinator::kMaxExportedPrefixes) {
            break;
        }
        if (coord.exported_hashes.insert(rec.hash).second) {
            coord.prefix_ofs.write(rec.json_line.data(),
                                   static_cast<std::streamsize>(rec.json_line.size()));
            ++coord.prefix_counts[rec.k];
            coord.total_prefixes_exported.fetch_add(1, std::memory_order_relaxed);
        }
    }
    coord.prefix_ofs.flush();
}

// Native C++23 Z_8 difference-family Tabu search over 1 rotational base round:
// 35 = 4 orbits of 8 (8*o + x) + 3 fixed points (32, 33, 34).
// When r9_cap_mode is true, enforces fixed points in 4-groups and <=6 per orbit in 5-groups,
// then fills round 8 greedily for R=9 seeding.
bool try_z8_rotational_solve(SearchState& out_st,
                             XorShift64& rng,
                             bool r9_cap_mode,
                             std::uint64_t& moves_eval,
                             const std::atomic<bool>& stop_flag,
                             std::chrono::steady_clock::time_point deadline) {
    auto eval_z8_cost = [r9_cap_mode](const std::array<std::array<int, 5>, kNumGroups>& grp) -> int {
        std::array<std::array<int, 4>, 4> intra{};
        std::array<std::array<std::array<int, 8>, 4>, 4> cross{};
        std::array<std::array<int, 4>, 3> fix_orb{};
        std::array<int, 4> orb_five{};
        int cost = 0;

        for (int m = 0; m < kNumGroups; ++m) {
            int s = kGroupCaps[m];
            for (int i = 0; i < s; ++i) {
                int u = grp[m][i];
                if (m >= kNumFourGroups) {
                    if (u >= 32) {
                        if (r9_cap_mode) {
                            cost += 20;
                        }
                    } else {
                        ++orb_five[u / 8];
                    }
                }
                for (int j = i + 1; j < s; ++j) {
                    int a = u;
                    int b = grp[m][j];
                    if (a > b) {
                        std::swap(a, b);
                    }
                    if (a >= 32 && b >= 32) {
                        cost += 10;
                    } else if (b >= 32) {
                        int f = b - 32;
                        int o = a / 8;
                        if (++fix_orb[f][o] > 1) {
                            cost += 5;
                        }
                    } else {
                        int oa = a / 8;
                        int xa = a % 8;
                        int ob = b / 8;
                        int xb = b % 8;
                        if (oa == ob) {
                            int d = (xb - xa + 8) % 8;
                            if (d == 4) {
                                cost += 10;
                            } else if (++intra[oa][(d <= 3) ? d : (8 - d)] > 1) {
                                cost += 5;
                            }
                        } else {
                            int d = (xb - xa + 8) % 8;
                            if (++cross[oa][ob][d] > 1) {
                                cost += 5;
                            }
                        }
                    }
                }
            }
        }
        if (r9_cap_mode) {
            for (int o = 0; o < 4; ++o) {
                if (orb_five[o] > 6) {
                    cost += (orb_five[o] - 6) * 20;
                }
            }
        }
        return cost;
    };

    std::array<int, kNumGolfers> perm{};
    std::iota(perm.begin(), perm.end(), 0);
    for (int i = kNumGolfers - 1; i > 0; --i) {
        std::swap(perm[i], perm[rng.next_int(i + 1)]);
    }

    for (int restart = 0; restart < 4 && !stop_flag.load(std::memory_order_relaxed); ++restart) {
        if (std::chrono::steady_clock::now() >= deadline) {
            break;
        }
        std::array<int, kNumGolfers> ids{};
        std::iota(ids.begin(), ids.end(), 0);
        for (int i = kNumGolfers - 1; i > 0; --i) {
            std::swap(ids[i], ids[rng.next_int(i + 1)]);
        }
        std::array<std::array<int, 5>, kNumGroups> grp{};
        int idx = 0;
        for (int m = 0; m < kNumGroups; ++m) {
            for (int k = 0; k < kGroupCaps[m]; ++k) {
                grp[m][k] = ids[idx++];
            }
        }

        int cur = eval_z8_cost(grp);
        int best = cur;
        std::array<std::array<std::uint64_t, kNumGroups>, kNumGolfers> tabu{};

        for (std::uint64_t iter = 1; iter <= 25000 && best > 0; ++iter) {
            if ((iter & 127ULL) == 0ULL &&
                (stop_flag.load(std::memory_order_relaxed) ||
                 std::chrono::steady_clock::now() >= deadline)) {
                return false;
            }
            int bm1 = -1, bi1 = -1, bm2 = -1, bi2 = -1;
            int bd = std::numeric_limits<int>::max();
            int ties = 0;

            for (int m1 = 0; m1 < kNumGroups; ++m1) {
                for (int i1 = 0; i1 < kGroupCaps[m1]; ++i1) {
                    for (int m2 = m1 + 1; m2 < kNumGroups; ++m2) {
                        for (int i2 = 0; i2 < kGroupCaps[m2]; ++i2) {
                            int u1 = grp[m1][i1];
                            int u2 = grp[m2][i2];
                            std::swap(grp[m1][i1], grp[m2][i2]);
                            int nc = eval_z8_cost(grp);
                            std::swap(grp[m1][i1], grp[m2][i2]);
                            ++moves_eval;

                            int d = nc - cur;
                            bool is_t = (tabu[u1][m2] > iter || tabu[u2][m1] > iter);
                            if (is_t && nc >= best) {
                                continue;
                            }
                            if (d < bd) {
                                bd = d;
                                bm1 = m1;
                                bi1 = i1;
                                bm2 = m2;
                                bi2 = i2;
                                ties = 1;
                            } else if (d == bd && rng.next_int(++ties) == 0) {
                                bm1 = m1;
                                bi1 = i1;
                                bm2 = m2;
                                bi2 = i2;
                            }
                        }
                    }
                }
            }

            if (bm1 >= 0) {
                int u1 = grp[bm1][bi1];
                int u2 = grp[bm2][bi2];
                std::swap(grp[bm1][bi1], grp[bm2][bi2]);
                cur += bd;
                std::uint64_t ten = static_cast<std::uint64_t>(4 + rng.next_int(7));
                tabu[u1][bm1] = iter + ten;
                tabu[u2][bm2] = iter + ten;
                if (cur < best) {
                    best = cur;
                }
            }
        }

        if (best == 0) {
            for (int sh = 0; sh < 8; ++sh) {
                for (int m = 0; m < kNumGroups; ++m) {
                    std::uint64_t mask = 0;
                    for (int k = 0; k < kGroupCaps[m]; ++k) {
                        int g = grp[m][k];
                        int shifted = (g >= 32) ? g : (8 * (g / 8) + ((g % 8 + sh) % 8));
                        mask |= (1ULL << perm[shifted]);
                    }
                    out_st.group_mask[sh][m] = mask;
                }
            }
            if (out_st.num_rounds == 8) {
                out_st.recompute_metrics();
                return out_st.total_collisions == 0;
            }
            int saved = out_st.num_rounds;
            out_st.num_rounds = 8;
            out_st.recompute_metrics();
            out_st.num_rounds = saved;
            for (int r = 8; r < out_st.num_rounds; ++r) {
                out_st.group_mask[r].fill(0);
                out_st.greedy_build_round(r, rng);
            }
            return true;
        }
    }
    return false;
}

// Exact 1-round bitmask clique-partition repair when clearing 1 round leaves 0 collisions.
bool solve_one_round_exact(SearchState& st, int r_target) {
    SearchState tmp = st;
    tmp.clear_round(r_target);
    if (tmp.total_collisions != 0) {
        return false;
    }
    if (tmp.use_five_cap && tmp.cap_excess > 0) {
        return false;
    }

    const std::uint64_t all_mask = (1ULL << kNumGolfers) - 1ULL;
    std::array<std::uint64_t, kNumGolfers> free_adj{};
    std::uint64_t must_four_mask = 0;
    for (int u = 0; u < kNumGolfers; ++u) {
        free_adj[u] = (all_mask ^ tmp.adj_ge1[u]) & ~(1ULL << u);
        if (tmp.use_five_cap && tmp.five_cnt[u] >= kFiveCap) {
            must_four_mask |= (1ULL << u);
        }
    }

    std::array<std::uint64_t, kNumGroups> out_groups{};
    int nodes = 0;
    constexpr int kMaxNodes = 250000;

    auto dfs = [&](auto& self, std::uint64_t rem, int f4_left, int f5_left) -> bool {
        if (rem == 0) {
            return f4_left == 0 && f5_left == 0;
        }
        if (++nodes > kMaxNodes) {
            return false;
        }
        int best_u = -1;
        int best_deg = 999;
        for (std::uint64_t t = rem; t != 0; t &= (t - 1ULL)) {
            int u = std::countr_zero(t);
            int d = std::popcount(free_adj[u] & rem);
            if (d < 3) {
                return false;
            }
            if (d < best_deg) {
                best_deg = d;
                best_u = u;
            }
        }

        std::uint64_t c1 = free_adj[best_u] & rem;
        if (f5_left > 0 && best_deg >= 4 && ((must_four_mask >> best_u) & 1ULL) == 0) {
            std::uint64_t c1_five = c1 & ~must_four_mask;
            for (std::uint64_t t1 = c1_five; t1 != 0; t1 &= (t1 - 1ULL)) {
                int a = std::countr_zero(t1);
                std::uint64_t c2 = c1_five & free_adj[a] & (~((1ULL << (a + 1)) - 1ULL));
                for (std::uint64_t t2 = c2; t2 != 0; t2 &= (t2 - 1ULL)) {
                    int b = std::countr_zero(t2);
                    std::uint64_t c3 = c2 & free_adj[b] & (~((1ULL << (b + 1)) - 1ULL));
                    for (std::uint64_t t3 = c3; t3 != 0; t3 &= (t3 - 1ULL)) {
                        int c = std::countr_zero(t3);
                        std::uint64_t c4 = c3 & free_adj[c] & (~((1ULL << (c + 1)) - 1ULL));
                        for (std::uint64_t t4 = c4; t4 != 0; t4 &= (t4 - 1ULL)) {
                            int d = std::countr_zero(t4);
                            std::uint64_t gmask = (1ULL << best_u) | (1ULL << a) |
                                                  (1ULL << b) | (1ULL << c) | (1ULL << d);
                            out_groups[4 + f5_left] = gmask;
                            if (self(self, rem ^ gmask, f4_left, f5_left - 1)) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        if (f4_left > 0) {
            for (std::uint64_t t1 = c1; t1 != 0; t1 &= (t1 - 1ULL)) {
                int a = std::countr_zero(t1);
                std::uint64_t c2 = c1 & free_adj[a] & (~((1ULL << (a + 1)) - 1ULL));
                for (std::uint64_t t2 = c2; t2 != 0; t2 &= (t2 - 1ULL)) {
                    int b = std::countr_zero(t2);
                    std::uint64_t c3 = c2 & free_adj[b] & (~((1ULL << (b + 1)) - 1ULL));
                    for (std::uint64_t t3 = c3; t3 != 0; t3 &= (t3 - 1ULL)) {
                        int c = std::countr_zero(t3);
                        std::uint64_t gmask = (1ULL << best_u) | (1ULL << a) |
                                              (1ULL << b) | (1ULL << c);
                        out_groups[f4_left - 1] = gmask;
                        if (self(self, rem ^ gmask, f4_left - 1, f5_left)) {
                            return true;
                        }
                    }
                }
            }
        }
        return false;
    };

    if (!dfs(dfs, all_mask, 5, 3)) {
        return false;
    }

    for (int m = 0; m < kNumGroups; ++m) {
        tmp.group_mask[r_target][m] = out_groups[m];
    }
    tmp.recompute_metrics();
    st = tmp;
    return st.is_solution();
}

// Directed cross-round ejection chain (up to kMaxLinks rounds):
// Follows a newly created colliding pair (p, q) into the other round r_next where (p, q)
// shares a group, attempting to eject p or q to achieve net negative delta_E.
bool try_ejection_chain(SearchState& st,
                        XorShift64& rng,
                        double temperature,
                        bool allow_sa_accept,
                        int& out_delta_e,
                        std::uint64_t& moves_eval) {
    struct UndoStep {
        int r;
        int u;
        int old_a;
        int v;
        int old_b;
    };
    constexpr int kMaxLinks = 6;
    std::array<UndoStep, kMaxLinks> undo{};
    int depth = 0;

    int r_cur = 0;
    int p1 = 0;
    st.pick_colliding_round_golfer(rng, r_cur, p1);
    int p2 = -1;
    {
        int a = st.golfer_group[r_cur][p1];
        std::uint64_t cm = st.group_mask[r_cur][a] & st.adj_ge2[p1];
        if (cm != 0) {
            p2 = pick_random_bit(cm, rng);
        }
    }

    std::uint32_t used_rounds = 0;
    int cum_delta = 0;

    auto revert_all = [&]() {
        while (depth > 0) {
            --depth;
            const auto& s = undo[depth];
            st.apply_swap(s.r, s.u, s.old_b, s.v, s.old_a);
        }
    };

    for (int link = 0; link < kMaxLinks; ++link) {
        used_rounds |= (1U << r_cur);
        int best_u = -1;
        int best_v = -1;
        int best_d = std::numeric_limits<int>::max();
        int ties = 0;

        auto scan_golfer = [&](int u) {
            if (u < 0) {
                return;
            }
            int a = st.golfer_group[r_cur][u];
            for (int b = 0; b < kNumGroups; ++b) {
                if (b == a) {
                    continue;
                }
                std::uint64_t tmp = st.group_mask[r_cur][b];
                while (tmp != 0) {
                    int v = std::countr_zero(tmp);
                    tmp &= (tmp - 1ULL);
                    ++moves_eval;
                    int d = st.eval_swap(r_cur, u, a, v, b);
                    if (d < best_d) {
                        best_d = d;
                        best_u = u;
                        best_v = v;
                        ties = 1;
                    } else if (d == best_d) {
                        ++ties;
                        if (rng.next_int(ties) == 0) {
                            best_u = u;
                            best_v = v;
                        }
                    }
                }
            }
        };

        scan_golfer(p1);
        if (p2 >= 0 && p2 != p1) {
            scan_golfer(p2);
        }

        if (best_u < 0 || cum_delta + best_d > 10) {
            break;
        }

        int a = st.golfer_group[r_cur][best_u];
        int b = st.golfer_group[r_cur][best_v];
        st.apply_swap(r_cur, best_u, a, best_v, b);
        undo[depth++] = {r_cur, best_u, a, best_v, b};
        cum_delta += best_d;

        if (cum_delta < 0) {
            out_delta_e = cum_delta;
            return true;
        }

        std::array<std::pair<int, int>, 16> new_colls{};
        int ncnt = 0;
        std::uint64_t m_u = (st.group_mask[r_cur][b] ^ (1ULL << best_u)) & st.adj_ge2[best_u];
        while (m_u != 0 && ncnt < 16) {
            int y = std::countr_zero(m_u);
            m_u &= (m_u - 1ULL);
            new_colls[ncnt++] = {best_u, y};
        }
        std::uint64_t m_v = (st.group_mask[r_cur][a] ^ (1ULL << best_v)) & st.adj_ge2[best_v];
        while (m_v != 0 && ncnt < 16) {
            int x = std::countr_zero(m_v);
            m_v &= (m_v - 1ULL);
            new_colls[ncnt++] = {best_v, x};
        }
        if (ncnt == 0) {
            break;
        }

        auto [nx_u, nx_v] = new_colls[rng.next_int(ncnt)];
        int next_r = -1;
        for (int r = 0; r < st.num_rounds; ++r) {
            if ((used_rounds & (1U << r)) == 0 &&
                st.golfer_group[r][nx_u] == st.golfer_group[r][nx_v]) {
                next_r = r;
                break;
            }
        }
        if (next_r < 0) {
            break;
        }
        r_cur = next_r;
        p1 = nx_u;
        p2 = nx_v;
    }

    bool accept = (cum_delta < 0) || (cum_delta == 0 && depth > 0 && rng.next_int(2) == 0);
    if (!accept && allow_sa_accept && depth > 0 && temperature > 1e-6) {
        accept = (rng.next_unit() < std::exp(-static_cast<double>(cum_delta) / temperature));
    }
    if (accept) {
        out_delta_e = cum_delta;
        return true;
    }

    revert_all();
    return false;
}

void run_sa_worker(int tid,
                   const Config& cfg,
                   SharedCoordinator& coord,
                   std::chrono::steady_clock::time_point deadline) {
    std::uint64_t seed = cfg.seed ^ (0x9e3779b97f4a7c15ULL * static_cast<std::uint64_t>(tid + 1));
    XorShift64 rng(seed);
    SearchState st(cfg.rounds);
    std::uint64_t local_moves = 0;

    if (cfg.rounds == 8 && cfg.allow_z8 && tid == 1) {
        if (try_z8_rotational_solve(st, rng, false, local_moves, coord.stop_flag, deadline)) {
            coord.total_moves.fetch_add(local_moves, std::memory_order_relaxed);
            try_record_global_best(st, cfg, coord, tid);
            return;
        }
    }

    bool used_z8_r9 = false;
    if (tid % 2 == 0) {
        st.init_balanced_random(rng);
    } else if (cfg.rounds == 9 && cfg.allow_z8 && tid == 5) {
        if (try_z8_rotational_solve(st, rng, true, local_moves, coord.stop_flag, deadline)) {
            used_z8_r9 = true;
        } else {
            st.init_algebraic_z7(rng);
        }
    } else {
        st.init_algebraic_z7(rng);
    }
    if (cfg.verify_invariants_mode && !st.verify_invariants()) {
        std::cerr << "[ERROR] Initial invariant failure on SA worker " << tid << "\n";
        return;
    }

    SearchState best_st = st;
    int worker_best_hard_e = st.hard_energy();
    int worker_best_e_at_hard = st.energy;
    int worker_best_e = st.energy;
    int local_best_e = st.energy;
    std::uint64_t steps_since_local_best = 0;
    std::uint64_t stagnant_ruins = 0;
    auto last_export_time = std::chrono::steady_clock::now();

    try_record_global_best(st, cfg, coord, tid);
    maybe_export_prefixes(st, cfg, coord);

    const double t_band = (cfg.rounds >= 9)
                              ? ((tid == 5) ? 2.25 : (2.05 + 0.08 * static_cast<double>(tid % 4)))
                              : (2.15 + 0.03 * static_cast<double>(tid % 5));
    const double t_init = used_z8_r9 ? t_band : 3.5;
    const double t_low = (cfg.rounds >= 9) ? ((tid == 5 || tid == 0) ? t_band : 1.85) : t_band;
    const double t_reheat = 2.4;
    double temp = t_init;
    double last_lut_temp = -1.0;

    constexpr int kLutMaxDelta = 128;
    std::array<std::uint32_t, kLutMaxDelta> prob_lut{};
    auto rebuild_lut = [&](double cur_t) {
        if (std::abs(cur_t - last_lut_temp) < 1e-6) {
            return;
        }
        last_lut_temp = cur_t;
        for (int d = 1; d < kLutMaxDelta; ++d) {
            double p = std::exp(-static_cast<double>(d) / cur_t);
            prob_lut[d] = static_cast<std::uint32_t>(p * 4294967295.0);
        }
    };
    rebuild_lut(temp);

    std::uint64_t iter = 0;
    std::uint64_t cycle_iter = used_z8_r9 ? 4000000ULL : 0ULL;
    while (!coord.stop_flag.load(std::memory_order_relaxed)) {
        if ((iter & 4095ULL) == 0ULL) {
            auto now = std::chrono::steady_clock::now();
            if (now >= deadline) {
                break;
            }
            if (now - last_export_time >= std::chrono::seconds(5)) {
                last_export_time = now;
                maybe_export_prefixes(st, cfg, coord);
            }
            if (cfg.verify_invariants_mode && !st.verify_invariants()) {
                std::cerr << "[ERROR] Mid-run invariant failure on SA worker " << tid << "\n";
                coord.stop_flag.store(true);
                break;
            }
            if (cycle_iter < 4000000ULL) {
                double t_start_c = (stagnant_ruins > 0) ? t_reheat : t_init;
                double frac = static_cast<double>(cycle_iter) / 4000000.0;
                temp = t_start_c * (1.0 - frac) + t_band * frac;
            } else if (cfg.rounds >= 9) {
                std::uint64_t cyc = (cycle_iter - 4000000ULL) % 16000000ULL;
                if (cyc == 0ULL && cycle_iter > 4000000ULL) {
                    st = best_st;
                    local_best_e = st.energy;
                }
                double frac = static_cast<double>(cyc) / 16000000.0;
                temp = t_band * (1.0 - frac) + t_low * frac;
            } else {
                temp = t_band;
            }
            rebuild_lut(temp);
        }

        if (steps_since_local_best > 50000ULL && cycle_iter >= 100000000ULL &&
            temp <= t_low + 0.15) {
            if (stagnant_ruins >= 3) {
                st = best_st;
                st.ruin_and_recreate(rng);
                st.ruin_and_recreate(rng);
                stagnant_ruins = 0;
            } else {
                st.ruin_and_recreate(rng);
                ++stagnant_ruins;
            }
            steps_since_local_best = 0;
            cycle_iter = 0;
            local_best_e = st.energy;
            temp = t_reheat;
            rebuild_lut(temp);
            local_moves += 35ULL * 8ULL;

            int h_e = st.hard_energy();
            bool improved_best = false;
            if (h_e < worker_best_hard_e ||
                (h_e == worker_best_hard_e && st.energy < worker_best_e_at_hard)) {
                worker_best_hard_e = h_e;
                worker_best_e_at_hard = st.energy;
                best_st = st;
                stagnant_ruins = 0;
                try_record_global_best(st, cfg, coord, tid);
                maybe_export_prefixes(st, cfg, coord);
                improved_best = true;
            }
            if (st.energy < worker_best_e) {
                worker_best_e = st.energy;
                if (!improved_best) {
                    maybe_export_prefixes(st, cfg, coord);
                }
            }
            if (st.is_solution()) {
                try_record_global_best(st, cfg, coord, tid);
                break;
            }
            ++iter;
            continue;
        }

        int roll = rng.next_int(100);
        if (roll < 75) {
            int r = 0;
            int u = 0;
            if (rng.next_int(100) < 80) {
                st.pick_colliding_round_golfer(rng, r, u);
            } else {
                r = rng.next_int(st.num_rounds);
                u = rng.next_int(kNumGolfers);
            }
            int a = st.golfer_group[r][u];
            int b = (a + 1 + rng.next_int(kNumGroups - 1)) % kNumGroups;
            int v = pick_random_bit(st.group_mask[r][b], rng);

            int d = st.eval_swap(r, u, a, v, b);
            ++local_moves;
            if (d <= 0 || (d < kLutMaxDelta && rng.next_u32() < prob_lut[d])) {
                st.apply_swap(r, u, a, v, b);
            }
        } else if (roll < 95) {
            int r = 0;
            int u = 0;
            if (rng.next_int(100) < 80) {
                st.pick_colliding_round_golfer(rng, r, u);
            } else {
                r = rng.next_int(st.num_rounds);
                u = rng.next_int(kNumGolfers);
            }
            int a = st.golfer_group[r][u];
            int b = (a + 1 + rng.next_int(kNumGroups - 1)) % kNumGroups;
            int c = (a + 1 + rng.next_int(kNumGroups - 2)) % kNumGroups;
            if (c == b) {
                c = (c + 1) % kNumGroups;
                if (c == a) {
                    c = (c + 1) % kNumGroups;
                }
            }
            int v = pick_random_bit(st.group_mask[r][b], rng);
            int w = pick_random_bit(st.group_mask[r][c], rng);

            int d = st.eval_cycle3(r, u, a, v, b, w, c);
            ++local_moves;
            if (d <= 0 || (d < kLutMaxDelta && rng.next_u32() < prob_lut[d])) {
                st.apply_cycle3(r, u, a, v, b, w, c);
            }
        } else {
            // 5% move slot: run directed ejection chain on 1-in-4 slots (fast + deep)
            if (rng.next_int(4) == 0) {
                int d = 0;
                try_ejection_chain(st, rng, temp, true, d, local_moves);
            } else {
                int r = 0;
                int u = 0;
                st.pick_colliding_round_golfer(rng, r, u);
                int a = st.golfer_group[r][u];
                int b = (a + 1 + rng.next_int(kNumGroups - 1)) % kNumGroups;
                int v = pick_random_bit(st.group_mask[r][b], rng);
                int d = st.eval_swap(r, u, a, v, b);
                ++local_moves;
                if (d <= 0 || (d < kLutMaxDelta && rng.next_u32() < prob_lut[d])) {
                    st.apply_swap(r, u, a, v, b);
                }
            }
        }

        if (st.energy < local_best_e) {
            local_best_e = st.energy;
            steps_since_local_best = 0;
        } else {
            ++steps_since_local_best;
        }

        {
            int h_e = st.hard_energy();
            bool improved_best = false;
            if (h_e < worker_best_hard_e ||
                (h_e == worker_best_hard_e && st.energy < worker_best_e_at_hard)) {
                worker_best_hard_e = h_e;
                worker_best_e_at_hard = st.energy;
                best_st = st;
                stagnant_ruins = 0;
                try_record_global_best(st, cfg, coord, tid);
                maybe_export_prefixes(st, cfg, coord);
                improved_best = true;
            }
            if (st.energy < worker_best_e) {
                worker_best_e = st.energy;
                if (!improved_best) {
                    maybe_export_prefixes(st, cfg, coord);
                }
            }
        }

        if (st.total_collisions == 1 && (!st.use_five_cap || st.cap_excess == 0)) {
            for (int rr = 0; rr < st.num_rounds; ++rr) {
                bool has_c = false;
                for (int g = 0; g < kNumGolfers; ++g) {
                    if ((st.group_mask[rr][st.golfer_group[rr][g]] & st.adj_ge2[g]) != 0) {
                        has_c = true;
                        break;
                    }
                }
                if (has_c && solve_one_round_exact(st, rr)) {
                    try_record_global_best(st, cfg, coord, tid);
                    break;
                }
            }
        }

        if (st.is_solution()) {
            try_record_global_best(st, cfg, coord, tid);
            break;
        }
        ++iter;
        ++cycle_iter;
    }

    if (cfg.verbose) {
        std::lock_guard<std::mutex> lock(coord.best_mutex);
        std::cout << "[WORKER tid=" << tid << " SA init=" << (tid % 2 == 0 ? "rand" : "algZ7")
                  << "] best_E=" << worker_best_e << " moves=" << local_moves << "\n";
    }
    coord.total_moves.fetch_add(local_moves, std::memory_order_relaxed);
}

void run_tabu_worker(int tid,
                     const Config& cfg,
                     SharedCoordinator& coord,
                     std::chrono::steady_clock::time_point deadline) {
    std::uint64_t seed = cfg.seed ^ (0xbf58476d1ce4e5b9ULL * static_cast<std::uint64_t>(tid + 1));
    XorShift64 rng(seed);
    SearchState st(cfg.rounds);

    if (tid % 2 == 0) {
        st.init_balanced_random(rng);
    } else {
        st.init_algebraic_z7(rng);
    }
    if (cfg.verify_invariants_mode && !st.verify_invariants()) {
        std::cerr << "[ERROR] Initial invariant failure on Tabu worker " << tid << "\n";
        return;
    }

    std::array<std::array<std::array<std::uint64_t, kNumGroups>, kNumGolfers>, kMaxRounds> tabu_until{};

    SearchState best_st = st;
    int worker_best_hard_e = st.hard_energy();
    int worker_best_e_at_hard = st.energy;
    int worker_best_e = st.energy;
    int local_best_e = st.energy;
    std::uint64_t iter = 1;
    std::uint64_t steps_since_local_best = 0;
    std::uint64_t stagnant_ruins = 0;
    std::uint64_t local_moves = 0;
    auto last_export_time = std::chrono::steady_clock::now();

    try_record_global_best(st, cfg, coord, tid);
    maybe_export_prefixes(st, cfg, coord);

    while (!coord.stop_flag.load(std::memory_order_relaxed)) {
        if ((iter & 255ULL) == 0ULL) {
            auto now = std::chrono::steady_clock::now();
            if (now >= deadline) {
                break;
            }
            if (now - last_export_time >= std::chrono::seconds(5)) {
                last_export_time = now;
                maybe_export_prefixes(st, cfg, coord);
            }
            if (cfg.verify_invariants_mode && !st.verify_invariants()) {
                std::cerr << "[ERROR] Mid-run invariant failure on Tabu worker " << tid << "\n";
                coord.stop_flag.store(true);
                break;
            }
        }

        if (steps_since_local_best > 50000ULL) {
            if (stagnant_ruins >= 3) {
                st = best_st;
                st.ruin_and_recreate(rng);
                st.ruin_and_recreate(rng);
                stagnant_ruins = 0;
            } else {
                st.ruin_and_recreate(rng);
                ++stagnant_ruins;
            }
            steps_since_local_best = 0;
            local_best_e = st.energy;
            local_moves += 35ULL * 8ULL;

            int h_e = st.hard_energy();
            bool improved_best = false;
            if (h_e < worker_best_hard_e ||
                (h_e == worker_best_hard_e && st.energy < worker_best_e_at_hard)) {
                worker_best_hard_e = h_e;
                worker_best_e_at_hard = st.energy;
                best_st = st;
                stagnant_ruins = 0;
                try_record_global_best(st, cfg, coord, tid);
                maybe_export_prefixes(st, cfg, coord);
                improved_best = true;
            }
            if (st.energy < worker_best_e) {
                worker_best_e = st.energy;
                if (!improved_best) {
                    maybe_export_prefixes(st, cfg, coord);
                }
            }
            if (st.is_solution()) {
                try_record_global_best(st, cfg, coord, tid);
                break;
            }
            ++iter;
            continue;
        }

        struct CandPair {
            int r;
            int u;
        };
        std::array<CandPair, kMaxRounds * kNumGolfers> frontier{};
        int frontier_cnt = 0;
        if (st.global_colliding_mask != 0) {
            std::uint64_t gm = st.global_colliding_mask;
            while (gm != 0) {
                int u = std::countr_zero(gm);
                gm &= (gm - 1ULL);
                for (int r = 0; r < st.num_rounds; ++r) {
                    int a = st.golfer_group[r][u];
                    if ((st.group_mask[r][a] & st.adj_ge2[u]) != 0) {
                        frontier[frontier_cnt++] = {r, u};
                    }
                }
            }
        } else if (st.use_five_cap && st.cap_excess > 0) {
            for (int u = 0; u < kNumGolfers; ++u) {
                if (st.five_cnt[u] > kFiveCap) {
                    for (int r = 0; r < st.num_rounds; ++r) {
                        if (st.golfer_group[r][u] >= kNumFourGroups) {
                            frontier[frontier_cnt++] = {r, u};
                        }
                    }
                }
            }
        }
        if (frontier_cnt == 0) {
            frontier[frontier_cnt++] = {rng.next_int(st.num_rounds), rng.next_int(kNumGolfers)};
        } else if (frontier_cnt > 24) {
            for (int i = 0; i < 24; ++i) {
                int j = i + rng.next_int(frontier_cnt - i);
                std::swap(frontier[i], frontier[j]);
            }
            frontier_cnt = 24;
        }

        int roll = rng.next_int(100);
        if (roll < 75) {
            int best_r = -1;
            int best_u = -1;
            int best_v = -1;
            int best_delta = std::numeric_limits<int>::max();
            int ties = 0;

            int fallback_r = -1;
            int fallback_u = -1;
            int fallback_v = -1;
            int fallback_delta = std::numeric_limits<int>::max();

            for (int f = 0; f < frontier_cnt; ++f) {
                int r = frontier[f].r;
                int u = frontier[f].u;
                int a = st.golfer_group[r][u];
                for (int b = 0; b < kNumGroups; ++b) {
                    if (b == a) {
                        continue;
                    }
                    std::uint64_t tmp = st.group_mask[r][b];
                    while (tmp != 0) {
                        int v = std::countr_zero(tmp);
                        tmp &= (tmp - 1ULL);
                        int d = st.eval_swap(r, u, a, v, b);
                        ++local_moves;

                        bool is_tabu = (tabu_until[r][u][b] > iter) ||
                                       (tabu_until[r][v][a] > iter);
                        bool aspirated = (st.energy + d < worker_best_e);

                        if (!is_tabu || aspirated) {
                            if (d < best_delta) {
                                best_delta = d;
                                best_r = r;
                                best_u = u;
                                best_v = v;
                                ties = 1;
                            } else if (d == best_delta) {
                                ++ties;
                                if (rng.next_int(ties) == 0) {
                                    best_r = r;
                                    best_u = u;
                                    best_v = v;
                                }
                            }
                        } else if (d < fallback_delta) {
                            fallback_delta = d;
                            fallback_r = r;
                            fallback_u = u;
                            fallback_v = v;
                        }
                    }
                }
            }

            if (best_u < 0 && fallback_u >= 0) {
                best_r = fallback_r;
                best_u = fallback_u;
                best_v = fallback_v;
                best_delta = fallback_delta;
            }

            if (best_u >= 0) {
                int a = st.golfer_group[best_r][best_u];
                int b = st.golfer_group[best_r][best_v];
                st.apply_swap(best_r, best_u, a, best_v, b);
                int base_ten = std::clamp(st.total_collisions / 2 + 1, 2, 6);
                std::uint64_t tenure = static_cast<std::uint64_t>(base_ten + rng.next_int(4));
                tabu_until[best_r][best_u][a] = iter + tenure;
                tabu_until[best_r][best_v][b] = iter + tenure;
            }
            ++steps_since_local_best;
        } else if (roll < 95) {
            int best_type = 0;
            int best_r = -1, best_u = -1, best_v = -1, best_w = -1;
            int best_b = -1, best_c = -1;
            int best_delta = std::numeric_limits<int>::max();
            int ties = 0;

            int sub_cnt = std::min(frontier_cnt, 4);
            for (int f = 0; f < sub_cnt; ++f) {
                int r = frontier[f].r;
                int u = frontier[f].u;
                int a = st.golfer_group[r][u];
                for (int b = 0; b < kNumGroups; ++b) {
                    if (b == a) {
                        continue;
                    }
                    std::uint64_t tmp = st.group_mask[r][b];
                    while (tmp != 0) {
                        int v = std::countr_zero(tmp);
                        tmp &= (tmp - 1ULL);
                        int d = st.eval_swap(r, u, a, v, b);
                        ++local_moves;
                        bool is_tabu = (tabu_until[r][u][b] > iter) ||
                                       (tabu_until[r][v][a] > iter);
                        bool aspirated = (st.energy + d < worker_best_e);
                        if (!is_tabu || aspirated) {
                            if (d < best_delta) {
                                best_delta = d;
                                best_type = 2;
                                best_r = r;
                                best_u = u;
                                best_v = v;
                                ties = 1;
                            } else if (d == best_delta) {
                                ++ties;
                                if (rng.next_int(ties) == 0) {
                                    best_type = 2;
                                    best_r = r;
                                    best_u = u;
                                    best_v = v;
                                }
                            }
                        }
                    }
                }
            }

            for (int s = 0; s < 48; ++s) {
                auto pick = frontier[rng.next_int(frontier_cnt)];
                int r = pick.r;
                int u = pick.u;
                int a = st.golfer_group[r][u];
                int b = (a + 1 + rng.next_int(kNumGroups - 1)) % kNumGroups;
                int c = (a + 1 + rng.next_int(kNumGroups - 2)) % kNumGroups;
                if (c == b) {
                    c = (c + 1) % kNumGroups;
                    if (c == a) {
                        c = (c + 1) % kNumGroups;
                    }
                }
                int v = pick_random_bit(st.group_mask[r][b], rng);
                int w = pick_random_bit(st.group_mask[r][c], rng);
                int d = st.eval_cycle3(r, u, a, v, b, w, c);
                ++local_moves;

                bool is_tabu = (tabu_until[r][u][b] > iter) ||
                               (tabu_until[r][v][c] > iter) ||
                               (tabu_until[r][w][a] > iter);
                bool aspirated = (st.energy + d < worker_best_e);
                if (!is_tabu || aspirated) {
                    if (d < best_delta) {
                        best_delta = d;
                        best_type = 3;
                        best_r = r;
                        best_u = u;
                        best_v = v;
                        best_w = w;
                        best_b = b;
                        best_c = c;
                        ties = 1;
                    } else if (d == best_delta) {
                        ++ties;
                        if (rng.next_int(ties) == 0) {
                            best_type = 3;
                            best_r = r;
                            best_u = u;
                            best_v = v;
                            best_w = w;
                            best_b = b;
                            best_c = c;
                        }
                    }
                }
            }

            if (best_type == 2) {
                int a = st.golfer_group[best_r][best_u];
                int b = st.golfer_group[best_r][best_v];
                st.apply_swap(best_r, best_u, a, best_v, b);
                int base_ten = std::clamp(st.total_collisions / 2 + 1, 2, 6);
                std::uint64_t tenure = static_cast<std::uint64_t>(base_ten + rng.next_int(4));
                tabu_until[best_r][best_u][a] = iter + tenure;
                tabu_until[best_r][best_v][b] = iter + tenure;
            } else if (best_type == 3) {
                int a = st.golfer_group[best_r][best_u];
                st.apply_cycle3(best_r, best_u, a, best_v, best_b, best_w, best_c);
                int base_ten = std::clamp(st.total_collisions / 2 + 1, 2, 6);
                std::uint64_t tenure = static_cast<std::uint64_t>(base_ten + rng.next_int(4));
                tabu_until[best_r][best_u][a] = iter + tenure;
                tabu_until[best_r][best_v][best_b] = iter + tenure;
                tabu_until[best_r][best_w][best_c] = iter + tenure;
            }
            ++steps_since_local_best;
        } else {
            int d = 0;
            try_ejection_chain(st, rng, 0.0, false, d, local_moves);
            ++steps_since_local_best;
        }

        if (st.energy < local_best_e) {
            local_best_e = st.energy;
            steps_since_local_best = 0;
        }

        {
            int h_e = st.hard_energy();
            bool improved_best = false;
            if (h_e < worker_best_hard_e ||
                (h_e == worker_best_hard_e && st.energy < worker_best_e_at_hard)) {
                worker_best_hard_e = h_e;
                worker_best_e_at_hard = st.energy;
                best_st = st;
                stagnant_ruins = 0;
                try_record_global_best(st, cfg, coord, tid);
                maybe_export_prefixes(st, cfg, coord);
                improved_best = true;
            }
            if (st.energy < worker_best_e) {
                worker_best_e = st.energy;
                if (!improved_best) {
                    maybe_export_prefixes(st, cfg, coord);
                }
            }
        }

        if (st.total_collisions == 1 && (!st.use_five_cap || st.cap_excess == 0)) {
            for (int rr = 0; rr < st.num_rounds; ++rr) {
                bool has_c = false;
                for (int g = 0; g < kNumGolfers; ++g) {
                    if ((st.group_mask[rr][st.golfer_group[rr][g]] & st.adj_ge2[g]) != 0) {
                        has_c = true;
                        break;
                    }
                }
                if (has_c && solve_one_round_exact(st, rr)) {
                    try_record_global_best(st, cfg, coord, tid);
                    break;
                }
            }
        }

        if (st.is_solution()) {
            try_record_global_best(st, cfg, coord, tid);
            break;
        }
        ++iter;
    }

    if (cfg.verbose) {
        std::lock_guard<std::mutex> lock(coord.best_mutex);
        std::cout << "[WORKER tid=" << tid << " Tabu init=" << (tid % 2 == 0 ? "rand" : "algZ7")
                  << "] best_E=" << worker_best_e << " moves=" << local_moves << "\n";
    }
    coord.total_moves.fetch_add(local_moves, std::memory_order_relaxed);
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

bool parse_args(int argc, char** argv, Config& cfg) {
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto need_val = [&](const std::string& name) -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << name << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        if (arg == "--rounds") {
            if (!parse_int_strict(need_val(arg), cfg.rounds)) {
                std::cerr << "Invalid integer for --rounds\n";
                return false;
            }
        } else if (arg == "--threads") {
            if (!parse_int_strict(need_val(arg), cfg.threads)) {
                std::cerr << "Invalid integer for --threads\n";
                return false;
            }
        } else if (arg == "--time") {
            if (!parse_double_strict(need_val(arg), cfg.time_limit_sec) || cfg.time_limit_sec < 0.0) {
                std::cerr << "Invalid non-negative number for --time\n";
                return false;
            }
        } else if (arg == "--seed") {
            if (!parse_u64_strict(need_val(arg), cfg.seed)) {
                std::cerr << "Invalid unsigned integer for --seed\n";
                return false;
            }
        } else if (arg == "--out") {
            cfg.out_path = need_val(arg);
        } else if (arg == "--export-prefixes") {
            cfg.export_prefixes_path = need_val(arg);
        } else if (arg == "--verifier") {
            cfg.verifier_path = need_val(arg);
        } else if (arg == "--verify-invariants") {
            cfg.verify_invariants_mode = true;
        } else if (arg == "--verbose") {
            cfg.verbose = true;
        } else if (arg == "--no-z8") {
            cfg.allow_z8 = false;
        } else if (arg == "--help" || arg == "-h") {
            std::cout
                << "Usage: sgp_search [options]\n"
                << "  --rounds R               Number of rounds (1..12, default 9)\n"
                << "  --threads T              Worker threads (default 8)\n"
                << "  --time SEC               Time limit in seconds (default 60)\n"
                << "  --seed S                 RNG seed (default time-based)\n"
                << "  --out PATH               Output JSON path for best schedule\n"
                << "  --export-prefixes PATH   JSONL path for k=6,7 prefixes (R=9, coll<=4)\n"
                << "  --verifier PATH          Verifier path (default verifier/verify_sgp.py)\n"
                << "  --verify-invariants      Periodically check internal state invariants\n"
                << "  --verbose                Print per-worker progress\n";
            return false;
        } else {
            std::cerr << "Unknown option: " << arg << "\n";
            return false;
        }
    }

    if (cfg.rounds < 1 || cfg.rounds > kMaxRounds) {
        std::cerr << "--rounds must be in 1.." << kMaxRounds << "\n";
        return false;
    }
    if (cfg.threads < 1) {
        cfg.threads = 1;
    }
    if (cfg.seed == 0) {
        auto now = std::chrono::steady_clock::now().time_since_epoch().count();
        cfg.seed = static_cast<std::uint64_t>(now) ^ 0x5555555555555555ULL;
    }
    return true;
}

}  // namespace sgp

int main(int argc, char** argv) {
    sgp::Config cfg;
    if (!sgp::parse_args(argc, argv, cfg)) {
        return 1;
    }

    sgp::SharedCoordinator coord;
    if (cfg.rounds == 9 && !cfg.export_prefixes_path.empty()) {
        std::filesystem::path p(cfg.export_prefixes_path);
        if (!p.parent_path().empty()) {
            std::error_code ec;
            std::filesystem::create_directories(p.parent_path(), ec);
        }
        coord.prefix_ofs.open(p, std::ios::out | std::ios::trunc);
        if (!coord.prefix_ofs) {
            std::cerr << "Failed to open prefix export file: " << cfg.export_prefixes_path << "\n";
            return 1;
        }
    }

    auto start = std::chrono::steady_clock::now();
    auto deadline = start + std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                                std::chrono::duration<double>(cfg.time_limit_sec));

    std::vector<std::thread> workers;
    workers.reserve(static_cast<std::size_t>(cfg.threads));
    for (int t = 0; t < cfg.threads; ++t) {
        if ((t / 2) % 2 == 0) {
            workers.emplace_back(sgp::run_sa_worker, t, std::cref(cfg), std::ref(coord), deadline);
        } else {
            workers.emplace_back(sgp::run_tabu_worker, t, std::cref(cfg), std::ref(coord), deadline);
        }
    }

    for (auto& w : workers) {
        w.join();
    }

    auto end = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(end - start).count();
    std::uint64_t moves = coord.total_moves.load();
    double mps = (elapsed > 0.0) ? (static_cast<double>(moves) / elapsed) : 0.0;

    if (!cfg.out_path.empty() && !coord.found_zero.load() && !coord.global_best_schedule.empty()) {
        sgp::write_file_atomic(cfg.out_path, sgp::schedule_to_json(coord.global_best_schedule));
    }

    std::cout << std::fixed << std::setprecision(2)
              << "SUMMARY rounds=" << cfg.rounds
              << " threads=" << cfg.threads
              << " elapsed=" << elapsed << "s"
              << " moves=" << moves
              << " throughput=" << std::setprecision(0) << mps << " moves/s"
              << " best_collisions=" << coord.global_best_collisions
              << " best_cap_excess=" << coord.global_best_cap_excess
              << " best_energy=" << coord.global_best_energy
              << " zero_hit=" << (coord.found_zero.load() ? "true" : "false");

    if (cfg.rounds == 9 && !cfg.export_prefixes_path.empty()) {
        std::cout << " prefixes_exported=" << coord.total_prefixes_exported.load()
                  << " (k6=" << coord.prefix_counts[6]
                  << ",k7=" << coord.prefix_counts[7]
                  << ",k8=" << coord.prefix_counts[8] << ")";
    }
    std::cout << "\n";

    return 0;
}
