#pragma once

#include <cstdint>
#include <vector>

namespace wow40 {

struct PathCoverResult {
    int p;
    std::vector<std::pair<int, int>> edges;
};

bool is_connected(const std::uint64_t* adj, int n, std::uint64_t* comp_mask_out = nullptr);

int exact_path_cover(const std::uint64_t* adj, int n,
                     std::vector<std::pair<int, int>>* edges_out = nullptr);

bool check_path_cover_at_most(const std::uint64_t* adj, int n, int max_paths,
                              std::vector<std::pair<int, int>>* edges_out = nullptr);

int exact_max_bipartite(const std::uint64_t* adj, int n);

int exact_max_forest(const std::uint64_t* adj, int n, std::uint64_t* mask_out = nullptr);

bool find_forest_at_least(const std::uint64_t* adj, int n, int target_f,
                          std::uint64_t* forest_mask_out);

bool eval_invariants_bounded(const std::uint64_t* adj, int n, std::uint64_t node_limit,
                             int* p_out, int* b_out, int* f_out);

}  // namespace wow40

extern "C" {

int find_disconnected_cut(const std::uint64_t* adj, int n, std::uint64_t* comp_mask);

int check_path_cover_lt(const std::uint64_t* adj, int n, int target_P,
                        int* out_edges, int* num_edges);

int find_induced_forest_ge(const std::uint64_t* adj, int n, int target_F,
                           std::uint64_t* forest_mask);

int find_induced_forests_batch(const std::uint64_t* adj, int n, int target_F,
                               int max_count, std::uint64_t* out_masks);

void eval_all_invariants(const std::uint64_t* adj, int n,
                         int* p_out, int* b_out, int* f_out);

}  // extern "C"
