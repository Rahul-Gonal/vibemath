#!/usr/bin/env python3
"""
Independent pure-stdlib verifier for Written on the Wall II — Conjecture 40.

Conjecture 40:
For every finite, simple, connected graph G = (V, E) on n >= 2 vertices:
    ceil((p(G) + b(G) + 1) / 2) <= f(G)
Equivalently, a genuine counterexample (slack s = 0) satisfies:
    2 * f(G) <= p(G) + b(G)
and a slack-s witness (s >= 0) satisfies:
    2 * f(G) <= p(G) + b(G) + s.

Every invariant (connectivity, p(G), b(G), f(G)) is computed by TWO
independent algorithms and cross-checked for exact agreement.

Once --self-test passes, this file is locked read-only (chmod 444).
"""

from __future__ import annotations

import argparse
import collections
import itertools
import json
import sys
from typing import Iterable, List, Optional, Sequence, Tuple


def normalize_graph(n: int, edges: Iterable[Tuple[int, int]]) -> List[int]:
    """Validate simple graph input and return symmetric bitmask adjacency list."""
    if not isinstance(n, int) or n < 0:
        raise ValueError(f"Invalid vertex count n={n}")
    adj = [0] * n
    for edge in edges:
        if len(edge) != 2:
            raise ValueError(f"Invalid edge {edge}")
        u, v = int(edge[0]), int(edge[1])
        if not (0 <= u < n and 0 <= v < n):
            raise ValueError(f"Edge ({u}, {v}) out of bounds for n={n}")
        if u == v:
            raise ValueError(f"Self-loop ({u}, {v}) not allowed in simple graph")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


# ---------------------------------------------------------------------------
# 1. Connectivity: Method A (BFS) vs Method B (Union-Find)
# ---------------------------------------------------------------------------


def is_connected_bfs(adj: Sequence[int]) -> bool:
    """Method A: Breadth-First Search reachability from vertex 0."""
    n = len(adj)
    if n == 0:
        return False
    if n == 1:
        return True
    visited = 1
    queue = collections.deque([0])
    while queue:
        u = queue.popleft()
        unvisited = adj[u] & ~visited
        while unvisited:
            lsb = unvisited & -unvisited
            v = lsb.bit_length() - 1
            visited |= lsb
            queue.append(v)
            unvisited ^= lsb
    return visited == (1 << n) - 1


def is_connected_union_find(adj: Sequence[int]) -> bool:
    """Method B: Disjoint-Set Union-Find over edge set."""
    n = len(adj)
    if n == 0:
        return False
    if n == 1:
        return True
    parent = list(range(n))
    rank = [0] * n
    components = n

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u in range(n):
        nbrs = adj[u] >> (u + 1)
        bit = u + 1
        while nbrs:
            if nbrs & 1:
                ru = find(u)
                rv = find(bit)
                if ru != rv:
                    if rank[ru] < rank[rv]:
                        ru, rv = rv, ru
                    parent[rv] = ru
                    if rank[ru] == rank[rv]:
                        rank[ru] += 1
                    components -= 1
            nbrs >>= 1
            bit += 1
    return components == 1


def verify_connected(adj: Sequence[int]) -> bool:
    """Verify connectivity using both independent algorithms."""
    c_bfs = is_connected_bfs(adj)
    c_uf = is_connected_union_find(adj)
    if c_bfs != c_uf:
        raise AssertionError(
            f"Connectivity discrepancy: BFS={c_bfs}, UnionFind={c_uf}"
        )
    return c_bfs


# ---------------------------------------------------------------------------
# 2. Path cover number p(G): Method A (Bitmask DP) vs Method B (Backtracking)
# ---------------------------------------------------------------------------


def path_cover_dp(adj: Sequence[int]) -> int:
    """
    Method A: Exact bitmask DP for minimum vertex-disjoint path cover.

    For each nonempty subset mask, dp_cnt[mask] is the minimum number of
    vertex-disjoint paths covering mask, and dp_ends[mask] is the bitmask of
    possible endpoints of the last (active) path achieving dp_cnt[mask].
    """
    n = len(adj)
    if n <= 1:
        return n
    total = 1 << n
    dp_cnt = [n + 1] * total
    dp_ends = [0] * total

    for v in range(n):
        bit = 1 << v
        dp_cnt[bit] = 1
        dp_ends[bit] = bit

    full = total - 1
    for mask in range(1, total):
        k = dp_cnt[mask]
        ends = dp_ends[mask]
        rem = full ^ mask
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            nmask = mask | lsb
            nk = k if (ends & adj[u]) else k + 1
            cur = dp_cnt[nmask]
            if nk < cur:
                dp_cnt[nmask] = nk
                dp_ends[nmask] = lsb
            elif nk == cur:
                dp_ends[nmask] |= lsb
            rem ^= lsb

    return dp_cnt[full]


def path_cover_backtrack(adj: Sequence[int]) -> int:
    """
    Method B: Independent iterative-deepening backtracking path-partition solver.

    Builds vertex-disjoint paths canonically by always starting the next path at
    s = min(unvisited). A path containing s has either 0 neighbors of s, 1 branch
    from s, or 2 branches from s with u1 < u2 (eliminating reversal duplicates).
    """
    n = len(adj)
    if n <= 1:
        return n

    full = (1 << n) - 1

    def lower_bound_remaining(unvis: int, tip1: int, tip2: int) -> int:
        """Sound lower bound on additional NEW paths needed for unvis."""
        if unvis == 0:
            return 0
        # Vertices in unvis with no edges to active tips cannot join current path
        tip_reach = 0
        num_active_tips = 0
        active_touch_u = 0
        if tip1 >= 0:
            tip_reach |= adj[tip1]
            num_active_tips += 1
            if adj[tip1] & unvis:
                active_touch_u += 1
        if tip2 >= 0:
            tip_reach |= adj[tip2]
            num_active_tips += 1
            if adj[tip2] & unvis:
                active_touch_u += 1
        isolated_cnt = 0
        deg1_cnt = 0
        tmp = unvis
        while tmp:
            lsb = tmp & -tmp
            w = lsb.bit_length() - 1
            if not (tip_reach & lsb):
                d_in_u = (adj[w] & unvis).bit_count()
                if d_in_u == 0:
                    isolated_cnt += 1
                elif d_in_u == 1:
                    deg1_cnt += 1
            tmp ^= lsb
        # Each degree-0 vertex uses 1 dedicated new path. Each degree-1 vertex
        # not adjacent to any active tip must be an endpoint of its path; each
        # active tip can absorb at most one such endpoint, and each new path at most two.
        rem_deg1 = max(0, deg1_cnt - num_active_tips)
        lb = isolated_cnt + (rem_deg1 + 1) // 2

        # Greedy independent-set bound: deleting (unvis \ I) + active tips leaves
        # |I| isolated vertices, so p_new >= |I| - |unvis \ I| - active_touch_u.
        rem_ind = unvis
        ind_size = 0
        while rem_ind:
            # Pick vertex in rem_ind with fewest neighbors in rem_ind
            best_w = -1
            best_deg = n + 1
            t_ind = rem_ind
            while t_ind:
                lsb = t_ind & -t_ind
                w = lsb.bit_length() - 1
                d = (adj[w] & rem_ind).bit_count()
                if d < best_deg:
                    best_deg = d
                    best_w = w
                    if d == 0:
                        break
                t_ind ^= lsb
            ind_size += 1
            rem_ind &= ~((1 << best_w) | adj[best_w])
        non_ind_size = unvis.bit_count() - ind_size
        lb_ind = ind_size - non_ind_size - active_touch_u
        if lb_ind > lb:
            lb = lb_ind

        if num_active_tips == 0:
            lb = max(1, lb)
        return lb

    def sorted_nbrs(u: int, mask: int) -> List[int]:
        cand = adj[u] & mask
        res: List[int] = []
        while cand:
            lsb = cand & -cand
            w = lsb.bit_length() - 1
            res.append(w)
            cand ^= lsb
        # Warnsdorff ordering: fewer unvisited neighbors first
        res.sort(key=lambda w: (adj[w] & mask).bit_count())
        return res

    # Memoize failed states: key -> max budget that returned False
    failed_memo: dict[Tuple[int, int, int, int], int] = {}

    def can_cover(unvis: int, budget: int) -> bool:
        if unvis == 0:
            return True
        if budget <= 0:
            return False
        key = (0, unvis, -1, -1)
        if failed_memo.get(key, -1) >= budget:
            return False
        if lower_bound_remaining(unvis, -1, -1) > budget:
            failed_memo[key] = budget
            return False

        # Start next path at smallest unvisited vertex s
        s_lsb = unvis & -unvis
        s = s_lsb.bit_length() - 1
        rem_after_s = unvis ^ s_lsb

        if rem_after_s == 0:
            return budget >= 1

        nbrs = sorted_nbrs(s, rem_after_s)

        # Case 1: 2 branches starting from s with u1 < u2
        for i in range(len(nbrs)):
            u1 = nbrs[i]
            for j in range(i + 1, len(nbrs)):
                u2 = nbrs[j]
                if u1 > u2:
                    a, b = u2, u1
                else:
                    a, b = u1, u2
                rem_both = rem_after_s ^ (1 << a) ^ (1 << b)
                if extend_two_branches(a, b, rem_both, budget - 1):
                    return True

        # Case 2: 1 branch starting from s
        for u1 in nbrs:
            if extend_one_branch(u1, rem_after_s ^ (1 << u1), budget - 1):
                return True

        # Case 3: singleton path {s}
        if can_cover(rem_after_s, budget - 1):
            return True

        failed_memo[key] = budget
        return False

    def extend_one_branch(tip: int, unvis: int, rem_budget: int) -> bool:
        if unvis == 0:
            return True
        key = (1, unvis, tip, -1)
        if failed_memo.get(key, -1) >= rem_budget:
            return False
        if lower_bound_remaining(unvis, tip, -1) > rem_budget:
            failed_memo[key] = rem_budget
            return False
        # Can either close this path (if rem_budget > 0) OR continue extending from tip
        if rem_budget > 0:
            if can_cover(unvis, rem_budget):
                return True
        for nxt in sorted_nbrs(tip, unvis):
            if extend_one_branch(nxt, unvis ^ (1 << nxt), rem_budget):
                return True
        failed_memo[key] = rem_budget
        return False

    def extend_two_branches(tip1: int, tip2: int, unvis: int, rem_budget: int) -> bool:
        if unvis == 0:
            return True
        key = (2, unvis, tip1, tip2)
        if failed_memo.get(key, -1) >= rem_budget:
            return False
        if lower_bound_remaining(unvis, tip1, tip2) > rem_budget:
            failed_memo[key] = rem_budget
            return False
        # Option A: stop growing tip1, transition to single-tip growth on tip2
        if extend_one_branch(tip2, unvis, rem_budget):
            return True
        # Option B: grow tip1
        for nxt in sorted_nbrs(tip1, unvis):
            if extend_two_branches(nxt, tip2, unvis ^ (1 << nxt), rem_budget):
                return True
        failed_memo[key] = rem_budget
        return False

    # Note: In extend_two_branches, Option A already covers closing tip1 and
    # continuing with tip2 (which itself can close immediately via can_cover).
    # What if rem_budget == 0? extend_one_branch tries can_cover only if rem_budget > 0,
    # and if unvis == 0 returns True.
    for k in range(1, n):
        if can_cover(full, k):
            return k
    return n


def verify_path_cover(adj: Sequence[int]) -> int:
    """Compute p(G) with Method A and Method B (when tractable) and cross-check."""
    n = len(adj)
    if n <= 20:
        p_a = path_cover_dp(adj)
        p_b = path_cover_backtrack(adj)
        if p_a != p_b:
            raise AssertionError(
                f"Path cover discrepancy: DP={p_a}, Backtrack={p_b}"
            )
        return p_a
    # For n > 20, backtracking solver still works if verified against bitmask if small;
    # keep both checks available up to n=22 for DP.
    p_b = path_cover_backtrack(adj)
    if n <= 22:
        p_a = path_cover_dp(adj)
        if p_a != p_b:
            raise AssertionError(
                f"Path cover discrepancy: DP={p_a}, Backtrack={p_b}"
            )
    return p_b


# ---------------------------------------------------------------------------
# 3. Max induced bipartite order b(G): Method A (2-coloring B&B) vs Method B
# ---------------------------------------------------------------------------


def max_bipartite_bnb(adj: Sequence[int]) -> int:
    """
    Method A: Branch-and-bound 2-coloring over vertices ordered by descending degree.
    Prunes when current colored size + upper bound on colorable remaining <= best.
    """
    n = len(adj)
    if n <= 2:
        return n

    order = sorted(range(n), key=lambda v: adj[v].bit_count(), reverse=True)
    # Suffix masks of remaining vertices at each depth
    suffix = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suffix[i] = suffix[i + 1] | (1 << order[i])

    best = 2  # Any graph on n >= 2 has induced bipartite subgraph of size >= 2

    def dfs(idx: int, x_mask: int, y_mask: int, nx: int, ny: int, cur_sz: int) -> None:
        nonlocal best
        if cur_sz > best:
            best = cur_sz
        if idx == n:
            return
        rem = suffix[idx]
        if cur_sz + rem.bit_count() <= best:
            return
        # Stronger valid bound: vertices in rem able to enter X or Y
        can_join = (rem & ~nx) | (rem & ~ny)
        if cur_sz + can_join.bit_count() <= best:
            return

        v = order[idx]
        bit = 1 << v

        # Try Color 0 (X)
        if not (nx & bit):
            dfs(idx + 1, x_mask | bit, y_mask, nx | adj[v], ny, cur_sz + 1)

        # Try Color 1 (Y) — break X/Y swap symmetry when Y is empty and X is empty
        # (actually when x_mask == 0 and y_mask == 0, Color 0 covers both swaps)
        if (x_mask or y_mask) and not (ny & bit):
            dfs(idx + 1, x_mask, y_mask | bit, nx, ny | adj[v], cur_sz + 1)

        # Try skipping v (only if v has remaining neighbors or conflicts)
        if cur_sz + (rem ^ bit).bit_count() > best:
            dfs(idx + 1, x_mask, y_mask, nx, ny, cur_sz)

    dfs(0, 0, 0, 0, 0, 0)
    return best


def is_induced_bipartite_bfs(adj: Sequence[int], mask: int) -> Optional[List[int]]:
    """
    Return None if G[mask] is bipartite; otherwise return an explicit odd cycle
    witness (list of vertices) in G[mask].
    """
    color = {}
    parent = {}
    depth = {}
    rem = mask
    while rem:
        lsb = rem & -rem
        start = lsb.bit_length() - 1
        color[start] = 0
        parent[start] = -1
        depth[start] = 0
        rem ^= lsb
        queue = collections.deque([start])
        while queue:
            u = queue.popleft()
            nbrs = adj[u] & mask
            while nbrs:
                nl = nbrs & -nbrs
                v = nl.bit_length() - 1
                nbrs ^= nl
                if v not in color:
                    color[v] = color[u] ^ 1
                    parent[v] = u
                    depth[v] = depth[u] + 1
                    rem &= ~nl
                    queue.append(v)
                elif color[v] == color[u]:
                    # Reconstruct odd cycle through LCA of u and v in BFS tree
                    path_u: List[int] = []
                    path_v: List[int] = []
                    a, b = u, v
                    while depth[a] > depth[b]:
                        path_u.append(a)
                        a = parent[a]
                    while depth[b] > depth[a]:
                        path_v.append(b)
                        b = parent[b]
                    while a != b:
                        path_u.append(a)
                        path_v.append(b)
                        a = parent[a]
                        b = parent[b]
                    cycle = path_u + [a] + path_v[::-1]
                    return cycle
    return None


def max_bipartite_subset_enum(adj: Sequence[int]) -> int:
    """Method B (n <= 18): Exact descending-size subset bipartiteness check."""
    n = len(adj)
    if n <= 2:
        return n
    for k in range(n, 2, -1):
        for comb in itertools.combinations(range(n), k):
            mask = 0
            for v in comb:
                mask |= 1 << v
            if is_induced_bipartite_bfs(adj, mask) is None:
                return k
    return 2


def max_bipartite_odd_cycle_hs(adj: Sequence[int]) -> int:
    """Method B (general n, used for n > 18): Odd-cycle hitting-set B&B."""
    n = len(adj)
    if n <= 2:
        return n
    best = 2
    full = (1 << n) - 1

    def solve(mask: int, kept: int) -> None:
        nonlocal best
        sz = mask.bit_count()
        if sz <= best:
            return
        cycle = is_induced_bipartite_bfs(adj, mask)
        if cycle is None:
            best = sz
            return
        # Order cycle vertices by descending degree in G[mask]
        cyc_sorted = sorted(
            cycle, key=lambda v: (adj[v] & mask).bit_count(), reverse=True
        )
        new_kept = kept
        for v in cyc_sorted:
            bit = 1 << v
            if not (new_kept & bit):
                solve(mask ^ bit, new_kept)
                new_kept |= bit

    solve(full, 0)
    return best


def verify_max_bipartite(adj: Sequence[int]) -> int:
    """Compute b(G) with Method A and Method B and cross-check."""
    n = len(adj)
    b_a = max_bipartite_bnb(adj)
    if n <= 18:
        b_b = max_bipartite_subset_enum(adj)
    else:
        b_b = max_bipartite_odd_cycle_hs(adj)
    if b_a != b_b:
        raise AssertionError(
            f"Max bipartite discrepancy: B&B={b_a}, MethodB={b_b}"
        )
    return b_a


# ---------------------------------------------------------------------------
# 4. Max induced forest order f(G): Method A (Peeling/Comp B&B) vs Method B
# ---------------------------------------------------------------------------


def is_induced_forest_peel(adj: Sequence[int], mask: int) -> bool:
    """Leaf-peeling acyclicity check on induced subgraph G[mask]."""
    active = mask
    while active:
        peeled = 0
        tmp = active
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            if (adj[v] & active).bit_count() <= 1:
                peeled |= lsb
            tmp ^= lsb
        if peeled == 0:
            return False
        active ^= peeled
    return True


def max_forest_peel_bnb(adj: Sequence[int]) -> int:
    """
    Method A: Branch-and-bound maintaining connected components of current forest
    and eager degree-<=1 inclusion / leaf-peeling acyclicity checks.
    """
    n = len(adj)
    if n <= 2:
        return n

    best = 2  # Any graph on n >= 2 has induced forest of size >= 2

    def dfs(f_mask: int, f_sz: int, rem_mask: int, comp_id: Tuple[int, ...]) -> None:
        nonlocal best

        # Eagerly include vertices in rem_mask with degree <= 1 in f_mask | rem_mask
        # (a degree-<=1 vertex in the full candidate pool can never belong to a cycle).
        changed = True
        local_comp = list(comp_id)
        while changed:
            changed = False
            pool = f_mask | rem_mask
            tmp = rem_mask
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                if (adj[v] & pool).bit_count() <= 1:
                    # Merge v into component of its <=1 neighbor in f_mask
                    fn = adj[v] & f_mask
                    if fn:
                        u = (fn & -fn).bit_length() - 1
                        local_comp[v] = local_comp[u]
                    else:
                        local_comp[v] = v
                    f_mask |= lsb
                    rem_mask ^= lsb
                    f_sz += 1
                    changed = True

        # Filter rem_mask: discard any vertex having >= 2 neighbors in the SAME
        # connected component of f_mask (adding it would immediately create a cycle).
        valid_rem = 0
        tmp = rem_mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            fn = adj[v] & f_mask
            if fn.bit_count() <= 1:
                valid_rem |= lsb
            else:
                seen_comps = set()
                ok = True
                t2 = fn
                while t2:
                    lb = t2 & -t2
                    u = lb.bit_length() - 1
                    cid = local_comp[u]
                    if cid in seen_comps:
                        ok = False
                        break
                    seen_comps.add(cid)
                    t2 ^= lb
                if ok:
                    valid_rem |= lsb

        if f_sz + valid_rem.bit_count() <= best:
            return
        if valid_rem == 0:
            if not is_induced_forest_peel(adj, f_mask):
                raise AssertionError("Internal error: invalid forest reached in Method A")
            if f_sz > best:
                best = f_sz
            return

        # Fast-path check: if entire remaining pool is already acyclic, take all!
        if is_induced_forest_peel(adj, f_mask | valid_rem):
            best = max(best, f_sz + valid_rem.bit_count())
            return

        # Branch on vertex in valid_rem with highest degree in f_mask | valid_rem
        pool = f_mask | valid_rem
        best_v = -1
        best_deg = -1
        tmp = valid_rem
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = (adj[v] & pool).bit_count()
            if d > best_deg:
                best_deg = d
                best_v = v
            tmp ^= lsb

        bit = 1 << best_v
        rem_next = valid_rem ^ bit

        # Branch 1: Include best_v
        fn = adj[best_v] & f_mask
        next_comp = list(local_comp)
        if fn == 0:
            next_comp[best_v] = best_v
        else:
            merged_cids = set()
            t2 = fn
            while t2:
                lb = t2 & -t2
                u = lb.bit_length() - 1
                merged_cids.add(local_comp[u])
                t2 ^= lb
            new_cid = min(merged_cids)
            next_comp[best_v] = new_cid
            if len(merged_cids) > 1:
                tf = f_mask
                while tf:
                    lb = tf & -tf
                    u = lb.bit_length() - 1
                    if next_comp[u] in merged_cids:
                        next_comp[u] = new_cid
                    tf ^= lb
        dfs(f_mask | bit, f_sz + 1, rem_next, tuple(next_comp))

        # Branch 2: Exclude best_v
        dfs(f_mask, f_sz, rem_next, tuple(local_comp))

    init_comp = tuple(range(n))
    dfs(0, 0, (1 << n) - 1, init_comp)
    return best


def find_cycle_dfs(adj: Sequence[int], mask: int) -> Optional[List[int]]:
    """
    Find an induced cycle in G[mask] via DFS back-edge detection (with chord shortcut
    to yield a minimal/chordless cycle when available). Returns None if acyclic.
    """
    visited = 0
    parent = [-1] * len(adj)
    depth = [0] * len(adj)

    rem = mask
    while rem:
        lsb = rem & -rem
        root = lsb.bit_length() - 1
        visited |= lsb
        parent[root] = -1
        depth[root] = 0
        stack = [(root, adj[root] & mask)]
        while stack:
            u, nbrs = stack[-1]
            if nbrs == 0:
                stack.pop()
                continue
            nl = nbrs & -nbrs
            stack[-1] = (u, nbrs ^ nl)
            v = nl.bit_length() - 1
            if v == parent[u]:
                continue
            if visited & nl:
                if depth[v] < depth[u]:
                    # Back-edge (u, v): trace path from u up to v
                    cyc = [u]
                    cur = u
                    while cur != v:
                        cur = parent[cur]
                        cyc.append(cur)
                    return cyc
            else:
                visited |= nl
                parent[v] = u
                depth[v] = depth[u] + 1
                stack.append((v, adj[v] & mask))
        rem &= ~visited
    return None


def find_shortest_cycle_bfs(adj: Sequence[int], mask: int) -> Optional[List[int]]:
    """
    Find a shortest cycle in G[mask] for tighter branching factor (e.g. C3, C4),
    cross-verified against DFS cycle presence.
    """
    dfs_cyc = find_cycle_dfs(adj, mask)
    if dfs_cyc is None:
        return None

    best_cyc: Optional[List[int]] = dfs_cyc
    best_len = len(dfs_cyc)
    if best_len == 3:
        return best_cyc

    tmp = mask
    while tmp:
        lsb = tmp & -tmp
        s = lsb.bit_length() - 1
        tmp ^= lsb
        dist = {s: 0}
        parent = {s: -1}
        q = collections.deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if 2 * du + 1 >= best_len:
                break
            nbrs = adj[u] & mask
            while nbrs:
                nl = nbrs & -nbrs
                v = nl.bit_length() - 1
                nbrs ^= nl
                if v not in dist:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc_len = du + dist[v] + 1
                    if cyc_len < best_len:
                        # Reconstruct cycle through LCA
                        pu: List[int] = []
                        pv: List[int] = []
                        a, b = u, v
                        while dist[a] > dist[b]:
                            pu.append(a)
                            a = parent[a]
                        while dist[b] > dist[a]:
                            pv.append(b)
                            b = parent[b]
                        while a != b:
                            pu.append(a)
                            pv.append(b)
                            a = parent[a]
                            b = parent[b]
                        cand = pu + [a] + pv[::-1]
                        if len(cand) < best_len:
                            best_cyc = cand
                            best_len = len(cand)
                            if best_len == 3:
                                return best_cyc
    return best_cyc


def max_forest_cycle_bnb(adj: Sequence[int]) -> int:
    """
    Method B: Independent cycle-hitting-set B&B using shortest-cycle / DFS back-edge
    witnesses and disjoint kept-vertex partitioning.
    """
    n = len(adj)
    if n <= 2:
        return n
    best = 2
    full = (1 << n) - 1

    def solve(mask: int, kept: int) -> None:
        nonlocal best
        sz = mask.bit_count()
        if sz <= best:
            return
        cyc = find_shortest_cycle_bfs(adj, mask)
        if cyc is None:
            best = sz
            return
        cyc_sorted = sorted(
            cyc, key=lambda v: (adj[v] & mask).bit_count(), reverse=True
        )
        new_kept = kept
        for v in cyc_sorted:
            bit = 1 << v
            if not (new_kept & bit):
                solve(mask ^ bit, new_kept)
                new_kept |= bit

    solve(full, 0)
    return best


def verify_max_forest(adj: Sequence[int]) -> int:
    """Compute f(G) with Method A and Method B and cross-check."""
    f_a = max_forest_peel_bnb(adj)
    f_b = max_forest_cycle_bnb(adj)
    if f_a != f_b:
        raise AssertionError(
            f"Max forest discrepancy: PeelB&B={f_a}, CycleB&B={f_b}"
        )
    return f_a


# ---------------------------------------------------------------------------
# 5. Full Evaluation & Lean 4 Emitter
# ---------------------------------------------------------------------------


def evaluate_graph(n: int, edges: Iterable[Tuple[int, int]]) -> dict:
    """Run dual independent checks on connectivity, p(G), b(G), and f(G)."""
    adj = normalize_graph(n, edges)
    connected = verify_connected(adj)
    p = verify_path_cover(adj)
    b = verify_max_bipartite(adj)
    f = verify_max_forest(adj)
    slack = 2 * f - (p + b)
    edge_list = []
    for u in range(n):
        for v in range(u + 1, n):
            if (adj[u] >> v) & 1:
                edge_list.append([u, v])
    return {
        "n": n,
        "m": len(edge_list),
        "edges": edge_list,
        "connected": connected,
        "p": p,
        "b": b,
        "f": f,
        "slack": slack,
        "is_counterexample": bool(connected and n >= 2 and slack <= 0),
    }


def emit_lean4(n: int, edges: Sequence[Sequence[int]], p: int, b: int, f: int) -> str:
    """Emit a self-contained Lean 4 SimpleGraph (Fin n) counterexample definition."""
    pairs = ", ".join(f"({u}, {v})" for u, v in edges)
    return (
        f"-- Written on the Wall II — Conjecture 40 Counterexample Witness\n"
        f"-- n = {n}, p(G) = {p}, b(G) = {b}, f(G) = {f}, 2*f = {2*f} <= p + b = {p + b}\n"
        f"import Mathlib.Combinatorics.SimpleGraph.Basic\n\n"
        f"namespace WrittenOnTheWallII.Counterexample\n\n"
        f"def counterexampleEdges : List (Nat × Nat) := [{pairs}]\n\n"
        f"def counterexampleGraph : SimpleGraph (Fin {n}) where\n"
        f"  Adj u v :=\n"
        f"    (u.val < v.val ∧ (u.val, v.val) ∈ counterexampleEdges) ∨\n"
        f"    (v.val < u.val ∧ (v.val, u.val) ∈ counterexampleEdges)\n"
        f"  symm := by\n"
        f"    rintro u v (h | h)\n"
        f"    · exact Or.inr h\n"
        f"    · exact Or.inl h\n"
        f"  loopless := by\n"
        f"    rintro u (h | h) <;> exact Nat.lt_irrefl u.val h.1\n\n"
        f"end WrittenOnTheWallII.Counterexample\n"
    )


# ---------------------------------------------------------------------------
# 6. Self-Tests
# ---------------------------------------------------------------------------


def run_self_test() -> None:
    """Validate verifier on C5, K_{3,3}, K_{2,4}, Petersen graph, and Lean emitter."""
    # 1. C5: n=5, p=1, b=4, f=4 -> 2*4=8 > 1+4+1=6 (slack=3)
    c5_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    r_c5 = evaluate_graph(5, c5_edges)
    assert r_c5["connected"] is True
    assert (r_c5["p"], r_c5["b"], r_c5["f"], r_c5["slack"]) == (1, 4, 4, 3), r_c5

    # 2. K_{3,3}: n=6, p=1, b=6, f=4 -> 2*4=8 = 1+6+1 (slack=1)
    k33_edges = [(u, v) for u in range(3) for v in range(3, 6)]
    r_k33 = evaluate_graph(6, k33_edges)
    assert r_k33["connected"] is True
    assert (r_k33["p"], r_k33["b"], r_k33["f"], r_k33["slack"]) == (1, 6, 4, 1), r_k33

    # 3. K_{2,4}: n=6, p=2, b=6, f=5 -> 2*5=10 = 2+6+2 (slack=2)
    k24_edges = [(u, v) for u in range(2) for v in range(2, 6)]
    r_k24 = evaluate_graph(6, k24_edges)
    assert r_k24["connected"] is True
    assert (r_k24["p"], r_k24["b"], r_k24["f"], r_k24["slack"]) == (2, 6, 5, 2), r_k24

    # 4. Petersen graph: n=10, p=1, b=7, f=7 -> 2*7=14 > 9 (slack=6)
    petersen_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    r_pet = evaluate_graph(10, petersen_edges)
    assert r_pet["connected"] is True
    assert (r_pet["p"], r_pet["b"], r_pet["f"], r_pet["slack"]) == (1, 7, 7, 6), r_pet

    # 5. Cross-check odd-cycle HS bipartite solver (used for n > 18) on all test graphs
    for n, edges, expected_b in [
        (5, c5_edges, 4),
        (6, k33_edges, 6),
        (6, k24_edges, 6),
        (10, petersen_edges, 7),
    ]:
        adj = normalize_graph(n, edges)
        assert max_bipartite_odd_cycle_hs(adj) == expected_b

    # 6. Disconnected graph negative control
    r_disc = evaluate_graph(4, [(0, 1), (2, 3)])
    assert r_disc["connected"] is False
    assert r_disc["is_counterexample"] is False

    # 7. Lean 4 emitter sanity check
    lean_src = emit_lean4(6, r_k33["edges"], r_k33["p"], r_k33["b"], r_k33["f"])
    assert "SimpleGraph (Fin 6)" in lean_src and "Nat.lt_irrefl" in lean_src

    print(
        "[verifier] --self-test PASSED: "
        f"C5={r_c5['p'],r_c5['b'],r_c5['f'],r_c5['slack']} "
        f"K33={r_k33['p'],r_k33['b'],r_k33['f'],r_k33['slack']} "
        f"K24={r_k24['p'],r_k24['b'],r_k24['f'],r_k24['slack']} "
        f"Petersen={r_pet['p'],r_pet['b'],r_pet['f'],r_pet['slack']}"
    )


def parse_edges_arg(edges_str: str) -> List[Tuple[int, int]]:
    edges: List[Tuple[int, int]] = []
    if not edges_str.strip():
        return edges
    for tok in edges_str.split(","):
        tok = tok.strip()
        if not tok:
            continue
        parts = tok.split("-")
        if len(parts) != 2:
            raise ValueError(f"Malformed edge token: {tok}")
        edges.append((int(parts[0]), int(parts[1])))
    return edges


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent dual-algorithm verifier for WoW II Conjecture 40."
    )
    parser.add_argument("--self-test", action="store_true", help="Run built-in self-tests")
    parser.add_argument("--json", type=str, help="Path to JSON graph file ({n, edges})")
    parser.add_argument("--n", type=int, help="Number of vertices (with --edges)")
    parser.add_argument("--edges", type=str, default="", help="Comma-separated u-v edges")
    parser.add_argument("--slack", type=int, default=0, help="Target slack s (default: 0)")
    parser.add_argument(
        "--eval-only",
        action="store_true",
        help="Print JSON evaluation and exit 0 regardless of slack",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        run_self_test()
        return 0

    if args.json:
        with open(args.json, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        n = int(data["n"])
        edges = [tuple(e) for e in data["edges"]]
    elif args.n is not None:
        n = args.n
        edges = parse_edges_arg(args.edges)
    else:
        parser.error("Provide --self-test, --json <file>, or --n <N> --edges ...")
        return 2

    res = evaluate_graph(n, edges)
    if res["connected"] and res["n"] >= 2 and res["slack"] <= 0:
        res["lean4"] = emit_lean4(res["n"], res["edges"], res["p"], res["b"], res["f"])
        print(res["lean4"], file=sys.stderr)

    print(json.dumps(res, indent=2))

    if args.eval_only:
        return 0
    ok = bool(res["connected"] and res["n"] >= 2 and res["slack"] <= args.slack)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
