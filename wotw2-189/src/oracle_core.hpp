#ifndef WOTW189_ORACLE_CORE_HPP
#define WOTW189_ORACLE_CORE_HPP

#include <cstdint>
#include <vector>

namespace wotw189 {

inline constexpr std::uint64_t all_vertices_mask(int n) noexcept {
    if (n <= 0) {
        return 0ULL;
    }
    if (n >= 64) {
        return ~std::uint64_t{0};
    }
    return (std::uint64_t{1} << n) - 1ULL;
}

struct EvenEvalResult {
    bool connected;
    int d1;
    int d2;
    int max_even;
    int sum_excess;
    int diam;
};

EvenEvalResult eval_even_excess_cpp(const std::uint64_t* adj, int n);

// Randomized Warnsdorff + Posa trials returning fraction of successful trials [0, trials]
int count_posa_ham_successes(
    const std::uint64_t* adj,
    int n,
    int trials,
    std::uint64_t seed
);

// Exact non-traceability oracle (Held-Karp for n <= 24, pruned B&B for n > 24).
// Returns true and fills out_path if a Hamiltonian path exists; false iff NON-TRACEABLE.
bool exact_ham_path(const std::uint64_t* adj, int n, std::vector<int>& out_path);

}  // namespace wotw189

extern "C" {

// Returns 1 if 2-connected; 0 otherwise with cut witness (out_art == -1 if disconnected).
int check_2connected_cut(
    const std::uint64_t* adj,
    int n,
    int* out_art,
    std::uint64_t* out_comp_a
);

// Finds up to max_paths edge-diverse Hamiltonian paths (or returns 0 if certified NON-TRACEABLE).
// out_paths must hold at least max_paths * n integers.
int find_diverse_ham_paths(
    const std::uint64_t* adj,
    int n,
    int max_paths,
    int* out_paths
);

// Fast bitset BFS evaluation for dense search and cross-checking.
void eval_even_excess(
    const std::uint64_t* adj,
    int n,
    int* out_d1,
    int* out_d2,
    int* out_max_even,
    int* out_sum_excess,
    int* out_diam
);

}  // extern "C"

#endif  // WOTW189_ORACLE_CORE_HPP
