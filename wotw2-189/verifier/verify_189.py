#!/usr/bin/env python3
"""Independent pure-stdlib verifier for Written on the Wall II — Conjecture 189.

Every invariant is computed by two independent algorithms and cross-checked:
  1. Graph validity (simple, undirected, 0..n-1, no self-loops/multi-edges).
  2. 2-connectivity (Tarjan articulation DFS vs. brute-force vertex-deletion BFS).
  3. (H_s) & diameter (per-vertex BFS vs. Floyd-Warshall APSP).
  4. Non-traceability (bitmask Held-Karp / pruned B&B vs. reversed-order B&B + optional cut check).

Exit codes:
  0: Confirmed witness (2-connected, diam condition met, H_s holds, non-traceable).
  1: Rejected witness (fails one or more required conditions).
  2: Invalid input / usage error / internal consistency failure.
"""

from __future__ import annotations

import argparse
import collections
import json
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple


INF = 10**9


def parse_graph6(g6: str) -> Tuple[int, List[Tuple[int, int]]]:
    """Parse a standard graph6 string into (n, sorted edge list)."""
    s = g6.strip()
    if s.startswith(">>graph6<<"):
        s = s[len(">>graph6<<") :]
    if not s:
        raise ValueError("Empty graph6 string")
    raw = [ord(c) - 63 for c in s]
    if any(x < 0 or x > 63 for x in raw):
        raise ValueError("Invalid character in graph6 string")

    idx = 0
    if raw[0] < 63:
        n = raw[0]
        idx = 1
    elif len(raw) >= 4 and raw[1] < 63:
        n = (raw[1] << 12) | (raw[2] << 6) | raw[3]
        idx = 4
    elif len(raw) >= 8 and raw[1] == 63:
        n = 0
        for b in raw[2:8]:
            n = (n << 6) | b
        idx = 8
    else:
        raise ValueError("Malformed graph6 vertex count header")

    total_bits = n * (n - 1) // 2
    needed_bytes = (total_bits + 5) // 6
    if len(raw) - idx != needed_bytes:
        raise ValueError(
            f"Malformed graph6 payload length: expected {needed_bytes}, got {len(raw) - idx}"
        )

    bits: List[int] = []
    for byte_val in raw[idx:]:
        for shift in range(5, -1, -1):
            bits.append((byte_val >> shift) & 1)

    edges: List[Tuple[int, int]] = []
    bit_pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[bit_pos]:
                edges.append((i, j))
            bit_pos += 1
    return n, sorted(edges)


def validate_graph(
    n: int,
    edges: Optional[Sequence[Sequence[int]]] = None,
    adj_masks: Optional[Sequence[int]] = None,
) -> Tuple[List[List[int]], List[int], List[Tuple[int, int]]]:
    """Validate simple undirected graph on 0..n-1 and return (adj_list, adj_masks, sorted_edges)."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 3:
        raise ValueError(f"Vertex count n must be an integer >= 3, got {n!r}")

    adj_set: List[Set[int]] = [set() for _ in range(n)]
    canonical_edges: Set[Tuple[int, int]] = set()

    if adj_masks is not None:
        if len(adj_masks) != n:
            raise ValueError(f"adj_masks length {len(adj_masks)} != n={n}")
        all_mask = (1 << n) - 1
        for u, m in enumerate(adj_masks):
            if not isinstance(m, int) or isinstance(m, bool) or m < 0 or (m & ~all_mask):
                raise ValueError(f"Invalid bitmask for vertex {u}: {m!r}")
            if (m >> u) & 1:
                raise ValueError(f"Self-loop detected on vertex {u}")
        for u in range(n):
            for v in range(u + 1, n):
                uv = (adj_masks[u] >> v) & 1
                vu = (adj_masks[v] >> u) & 1
                if uv != vu:
                    raise ValueError(f"Asymmetric adjacency between {u} and {v}")
                if uv:
                    adj_set[u].add(v)
                    adj_set[v].add(u)
                    canonical_edges.add((u, v))
    elif edges is not None:
        for e in edges:
            if not isinstance(e, (list, tuple)) or len(e) != 2:
                raise ValueError(f"Invalid edge entry: {e!r}")
            u, v = e
            if (
                not isinstance(u, int)
                or not isinstance(v, int)
                or isinstance(u, bool)
                or isinstance(v, bool)
            ):
                raise ValueError(f"Non-integer edge endpoint in {e!r}")
            if u < 0 or u >= n or v < 0 or v >= n:
                raise ValueError(f"Edge endpoint out of range [0, {n - 1}]: {e!r}")
            if u == v:
                raise ValueError(f"Self-loop detected on vertex {u}")
            a, b = (u, v) if u < v else (v, u)
            if (a, b) in canonical_edges:
                raise ValueError(f"Duplicate edge detected: ({a}, {b})")
            canonical_edges.add((a, b))
            adj_set[a].add(b)
            adj_set[b].add(a)
    else:
        raise ValueError("Either edges or adj_masks must be provided")

    adj_list = [sorted(s) for s in adj_set]
    masks = [0] * n
    for u, nbrs in enumerate(adj_list):
        m = 0
        for v in nbrs:
            m |= 1 << v
        masks[u] = m
    sorted_edges = sorted(canonical_edges)
    return adj_list, masks, sorted_edges


def check_2connected_tarjan(n: int, adj: Sequence[Sequence[int]]) -> Tuple[bool, bool, List[int]]:
    """Method A: Iterative Tarjan DFS for connectivity and articulation points."""
    disc = [-1] * n
    low = [0] * n
    parent = [-1] * n
    art_points: Set[int] = set()
    timer = 0
    root_children = 0

    # Iterative DFS frame: (u, neighbor_index)
    disc[0] = low[0] = 0
    timer = 1
    stack: List[Tuple[int, int]] = [(0, 0)]
    visited_count = 1

    while stack:
        u, idx = stack[-1]
        nbrs = adj[u]
        if idx < len(nbrs):
            stack[-1] = (u, idx + 1)
            v = nbrs[idx]
            if disc[v] == -1:
                parent[v] = u
                if u == 0:
                    root_children += 1
                disc[v] = low[v] = timer
                timer += 1
                visited_count += 1
                stack.append((v, 0))
            elif v != parent[u]:
                if disc[v] < low[u]:
                    low[u] = disc[v]
        else:
            stack.pop()
            p = parent[u]
            if p != -1:
                if low[u] < low[p]:
                    low[p] = low[u]
                if p != 0 and low[u] >= disc[p]:
                    art_points.add(p)

    if root_children >= 2:
        art_points.add(0)

    is_connected = visited_count == n
    if not is_connected:
        return False, False, []
    is_2conn = len(art_points) == 0
    return True, is_2conn, sorted(art_points)


def check_2connected_bruteforce(n: int, adj: Sequence[Sequence[int]]) -> Tuple[bool, bool, List[int]]:
    """Method B: Independent BFS connectivity + vertex-deletion connectivity check."""

    def bfs_count(excluded: int) -> int:
        start = 1 if excluded == 0 else 0
        seen = [False] * n
        seen[start] = True
        q = collections.deque([start])
        cnt = 1
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v != excluded and not seen[v]:
                    seen[v] = True
                    cnt += 1
                    q.append(v)
        return cnt

    is_connected = bfs_count(-1) == n
    if not is_connected:
        return False, False, []

    art_points = [v for v in range(n) if bfs_count(v) != n - 1]
    return True, len(art_points) == 0, art_points


def apsp_bfs(n: int, adj: Sequence[Sequence[int]]) -> List[List[int]]:
    """Method A: Per-vertex BFS all-pairs shortest path distances."""
    dists: List[List[int]] = []
    for src in range(n):
        d = [INF] * n
        d[src] = 0
        q = collections.deque([src])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for v in adj[u]:
                if d[v] == INF:
                    d[v] = du
                    q.append(v)
        dists.append(d)
    return dists


def apsp_floyd_warshall(n: int, adj: Sequence[Sequence[int]]) -> List[List[int]]:
    """Method B: Floyd-Warshall all-pairs shortest path distances."""
    d = [[INF] * n for _ in range(n)]
    for u in range(n):
        d[u][u] = 0
        for v in adj[u]:
            d[u][v] = 1
    for k in range(n):
        dk = d[k]
        for i in range(n):
            dik = d[i][k]
            if dik == INF:
                continue
            di = d[i]
            for j in range(n):
                alt = dik + dk[j]
                if alt < di[j]:
                    di[j] = alt
    return d


def find_ham_path_held_karp(n: int, masks: Sequence[int]) -> Optional[List[int]]:
    """Method A (n <= 22): Exact bit-parallel layer Held-Karp DP."""
    all_mask = (1 << n) - 1
    layers: List[Dict[int, int]] = []
    curr: Dict[int, int] = {1 << v: 1 << v for v in range(n)}
    layers.append(curr)

    for _step in range(1, n):
        nxt_layer: Dict[int, int] = {}
        for mask, endpoints in curr.items():
            rem = all_mask ^ mask
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                if endpoints & masks[v]:
                    nmask = mask | lsb
                    nxt_layer[nmask] = nxt_layer.get(nmask, 0) | lsb
        if not nxt_layer:
            return None
        curr = nxt_layer
        layers.append(curr)

    if all_mask not in curr or curr[all_mask] == 0:
        return None

    # Reconstruct Hamiltonian path backwards through layers
    end_mask = curr[all_mask]
    end_v = (end_mask & -end_mask).bit_length() - 1
    path = [end_v]
    mask = all_mask ^ (1 << end_v)
    curr_v = end_v
    for step in range(n - 2, -1, -1):
        prev_endpoints = layers[step][mask]
        cand = prev_endpoints & masks[curr_v]
        prev_v = (cand & -cand).bit_length() - 1
        path.append(prev_v)
        mask ^= 1 << prev_v
        curr_v = prev_v
    path.reverse()
    return path


def _can_complete_path(n: int, masks: Sequence[int], curr: int, unvisited: int) -> bool:
    """Sound structural pruning for unvisited subgraph G[unvisited | {curr}]."""
    if unvisited == 0:
        return True
    active = unvisited | (1 << curr)
    # 1. G[active] must be connected from curr
    seen = 1 << curr
    frontier = 1 << curr
    while frontier:
        nxt_frontier = 0
        f = frontier
        while f:
            lsb = f & -f
            u = lsb.bit_length() - 1
            f ^= lsb
            nxt_frontier |= masks[u] & active & ~seen
        seen |= nxt_frontier
        frontier = nxt_frontier
    if (seen & unvisited) != unvisited:
        return False

    # 2. Check leaf/degree-1 bounds in G[active] for vertices in unvisited
    if unvisited & (unvisited - 1):  # |unvisited| >= 2
        deg1_count = 0
        rem = unvisited
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            nbrs_active = masks[u] & active
            d = nbrs_active.bit_count()
            if d == 0:
                return False
            if d == 1:
                # If u's only neighbor in active is curr and |unvisited| >= 2, impossible
                if nbrs_active == (1 << curr):
                    return False
                deg1_count += 1
                if deg1_count > 1:
                    return False

    # 3. Single-cut check: removing any a in unvisited from G[active] leaves <= 2 components
    if unvisited.bit_count() >= 4:
        rem = unvisited
        while rem:
            lsb_a = rem & -rem
            rem ^= lsb_a
            sub = active ^ lsb_a
            # BFS from curr in sub
            comp1 = 1 << curr
            front = 1 << curr
            while front:
                nxt_f = 0
                f = front
                while f:
                    l = f & -f
                    u = l.bit_length() - 1
                    f ^= l
                    nxt_f |= masks[u] & sub & ~comp1
                comp1 |= nxt_f
                front = nxt_f
            rest = sub ^ comp1
            if rest:
                # rest must be a single connected component
                start_r = rest & -rest
                comp2 = start_r
                front = start_r
                while front:
                    nxt_f = 0
                    f = front
                    while f:
                        l = f & -f
                        u = l.bit_length() - 1
                        f ^= l
                        nxt_f |= masks[u] & rest & ~comp2
                    comp2 |= nxt_f
                    front = nxt_f
                if comp2 != rest:
                    return False
    return True


def find_ham_path_bnb(
    n: int, masks: Sequence[int], reverse_order: bool = False
) -> Optional[List[int]]:
    """Exact branch-and-bound Hamiltonian path solver with sound pruning."""
    all_mask = (1 << n) - 1
    order = list(range(n - 1, -1, -1)) if reverse_order else list(range(n))

    # Precompute neighbor lists sorted by fewest connections (Warnsdorff heuristic)
    nbr_lists: List[List[int]] = []
    for u in range(n):
        nbrs = [v for v in order if (masks[u] >> v) & 1]
        if reverse_order:
            nbrs.sort(key=lambda v: (masks[v].bit_count(), -v))
        else:
            nbrs.sort(key=lambda v: (masks[v].bit_count(), v))
        nbr_lists.append(nbrs)

    start_order = sorted(order, key=lambda v: (masks[v].bit_count(), -v if reverse_order else v))
    path: List[int] = []

    def dfs(curr: int, visited: int) -> bool:
        unvisited = all_mask ^ visited
        if unvisited == 0:
            return True
        if not _can_complete_path(n, masks, curr, unvisited):
            return False

        # Forced leaf in unvisited or general neighbor ordering
        cands = [v for v in nbr_lists[curr] if not ((visited >> v) & 1)]
        # Further order dynamically by remaining degree in unvisited
        cands.sort(key=lambda v: ((masks[v] & unvisited).bit_count(), -v if reverse_order else v))
        for nxt in cands:
            path.append(nxt)
            if dfs(nxt, visited | (1 << nxt)):
                return True
            path.pop()
        return False

    for start in start_order:
        path = [start]
        if dfs(start, 1 << start):
            return path
    return None


def verify_cut_witness(n: int, adj: Sequence[Sequence[int]], cut_vertices: Sequence[int]) -> Tuple[bool, int]:
    """Verify c(G - S) >= |S| + 2 polynomial non-traceability witness."""
    cut_set = set(cut_vertices)
    if len(cut_set) != len(cut_vertices):
        raise ValueError("Duplicate vertex in cut witness")
    for v in cut_set:
        if not isinstance(v, int) or isinstance(v, bool) or v < 0 or v >= n:
            raise ValueError(f"Cut vertex out of range: {v!r}")

    seen = [False] * n
    for v in cut_set:
        seen[v] = True
    components = 0
    for start in range(n):
        if not seen[start]:
            components += 1
            seen[start] = True
            q = collections.deque([start])
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if not seen[w]:
                        seen[w] = True
                        q.append(w)
    return components >= len(cut_set) + 2, components


def format_lean4(n: int, edges: Sequence[Tuple[int, int]], name: str = "counterexample189") -> str:
    """Emit Lean 4 SimpleGraph (Fin n) definition compatible with FormalConjectures."""
    edge_pairs = ", ".join(f"({u}, {v})" for u, v in edges)
    lines = [
        f"def {name}Edges : List (Nat × Nat) := [{edge_pairs}]",
        "",
        f"def {name} : SimpleGraph (Fin {n}) where",
        f"  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ {name}Edges ∨ (v.val, u.val) ∈ {name}Edges)",
        "  symm _ _ h := ⟨h.1.symm, h.2.symm⟩",
        "  loopless _ h := h.1 rfl",
    ]
    return "\n".join(lines)


def verify_graph(
    n: int,
    edges: Optional[Sequence[Sequence[int]]] = None,
    adj_masks: Optional[Sequence[int]] = None,
    slack: int = 0,
    allow_diam2_for_testing: bool = False,
    cut_witness: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    """Run full dual-verified validation of Conjecture 189 (with optional slack)."""
    if slack < 0:
        raise ValueError(f"slack must be >= 0, got {slack}")

    adj, masks, sorted_edges = validate_graph(n, edges=edges, adj_masks=adj_masks)

    # 1. Dual 2-connectivity
    conn_a, is_2conn_a, art_a = check_2connected_tarjan(n, adj)
    conn_b, is_2conn_b, art_b = check_2connected_bruteforce(n, adj)
    if conn_a != conn_b or is_2conn_a != is_2conn_b or art_a != art_b:
        raise AssertionError(
            f"Internal 2-connectivity discrepancy: Tarjan=({conn_a},{is_2conn_a},{art_a}) "
            f"vs Brute=({conn_b},{is_2conn_b},{art_b})"
        )

    # 2. Dual APSP & (H_s) & diameter
    dist_a = apsp_bfs(n, adj)
    dist_b = apsp_floyd_warshall(n, adj)
    if dist_a != dist_b:
        raise AssertionError("Internal APSP discrepancy between BFS and Floyd-Warshall")

    is_connected = all(d < INF for row in dist_a for d in row)
    if is_connected != conn_a:
        raise AssertionError("Internal connectivity discrepancy between DFS and APSP")

    degrees = sorted(len(adj[u]) for u in range(n))
    d1 = degrees[0]
    d2 = degrees[1]
    diam = max(max(row) for row in dist_a) if is_connected else INF
    dist_even = [sum(1 for dv in row if dv < INF and dv % 2 == 0) for row in dist_a]
    max_even = max(dist_even) if is_connected else INF
    rhs = d2 + 1 + slack
    h_s_holds = is_connected and (max_even <= rhs)
    min_diam = 2 if allow_diam2_for_testing else 3
    diam_holds = is_connected and (diam >= min_diam)

    # 3. Dual traceability
    if n <= 22:
        path_a = find_ham_path_held_karp(n, masks)
    else:
        path_a = find_ham_path_bnb(n, masks, reverse_order=False)
    path_b = find_ham_path_bnb(n, masks, reverse_order=True)

    # Validate any returned path explicitly
    for tag, p in (("A", path_a), ("B", path_b)):
        if p is not None:
            if len(p) != n or len(set(p)) != n:
                raise AssertionError(f"Method {tag} returned invalid path length/vertices: {p}")
            for i in range(n - 1):
                if not ((masks[p[i]] >> p[i + 1]) & 1):
                    raise AssertionError(f"Method {tag} returned non-edge ({p[i]}, {p[i+1]})")

    if (path_a is None) != (path_b is None):
        raise AssertionError(
            f"Internal traceability discrepancy: Method A={path_a is not None} vs Method B={path_b is not None}"
        )

    is_traceable = path_a is not None
    non_traceable = not is_traceable

    cut_valid = None
    cut_components = None
    if cut_witness is not None:
        cut_valid, cut_components = verify_cut_witness(n, adj, cut_witness)
        if cut_valid and is_traceable:
            raise AssertionError(
                f"Cut witness {cut_witness} has {cut_components} components >= |S|+2 yet path {path_a} was found!"
            )

    confirmed = bool(is_2conn_a and diam_holds and h_s_holds and non_traceable)

    reasons: List[str] = []
    if not is_connected:
        reasons.append("disconnected")
    elif not is_2conn_a:
        reasons.append(f"not 2-connected (articulations={art_a})")
    if is_connected and not diam_holds:
        reasons.append(f"diam={diam} < {min_diam}")
    if is_connected and not h_s_holds:
        reasons.append(f"H_{slack} fails: max_dist_even={max_even} > d2+1+{slack}={rhs}")
    if is_traceable:
        reasons.append("traceable (Hamiltonian path exists)")
    if cut_witness is not None and not cut_valid:
        reasons.append(f"supplied cut witness invalid (components={cut_components} < {len(cut_witness)+2})")

    return {
        "confirmed": confirmed,
        "n": n,
        "m": len(sorted_edges),
        "slack": slack,
        "allow_diam2_for_testing": allow_diam2_for_testing,
        "connected": is_connected,
        "two_connected": is_2conn_a,
        "articulation_points": art_a,
        "d1": d1,
        "d2": d2,
        "degree_sequence": degrees,
        "diameter": diam,
        "diam_holds": diam_holds,
        "dist_even": dist_even,
        "max_dist_even": max_even,
        "h_s_rhs": rhs,
        "h_s_holds": h_s_holds,
        "traceable": is_traceable,
        "non_traceable": non_traceable,
        "ham_path_witness": path_a,
        "cut_witness_valid": cut_valid,
        "cut_witness_components": cut_components,
        "reasons": reasons,
        "edges": [list(e) for e in sorted_edges],
    }


def _run_self_test() -> None:
    """Complete self-test suite with verified labeled graph counts."""
    # 1. C_5
    c5_edges = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0]]
    res_c5 = verify_graph(5, edges=c5_edges, slack=0, allow_diam2_for_testing=False)
    assert not res_c5["confirmed"]
    assert res_c5["two_connected"] and res_c5["h_s_holds"] and res_c5["traceable"]
    assert res_c5["max_dist_even"] == 3 and res_c5["d2"] == 2
    assert not verify_graph(5, edges=c5_edges, slack=0, allow_diam2_for_testing=True)["confirmed"]

    # 2. K_{2,4}
    k24_edges = [[a, b] for a in (0, 1) for b in (2, 3, 4, 5)]
    assert not verify_graph(6, edges=k24_edges, slack=0, allow_diam2_for_testing=False)["confirmed"]
    assert not verify_graph(6, edges=k24_edges, slack=0, allow_diam2_for_testing=True)["confirmed"]
    assert not verify_graph(6, edges=k24_edges, slack=1, allow_diam2_for_testing=False)["confirmed"]
    res_k24 = verify_graph(
        6, edges=k24_edges, slack=1, allow_diam2_for_testing=True, cut_witness=[0, 1]
    )
    assert res_k24["confirmed"]
    assert res_k24["d1"] == 2 and res_k24["d2"] == 2 and res_k24["max_dist_even"] == 4
    assert res_k24["cut_witness_valid"] and res_k24["cut_witness_components"] == 4

    # 3. Repeated minimum degrees and n=10, d2=4, s=1 witness
    n10_edges = [[4, 0], [4, 1]] + [[v, s] for v in range(5, 10) for s in range(4)]
    res_n10 = verify_graph(10, edges=n10_edges, slack=1, cut_witness=[0, 1, 2, 3])
    assert res_n10["confirmed"]
    assert res_n10["d1"] == 2 and res_n10["d2"] == 4
    assert res_n10["diameter"] == 3 and res_n10["max_dist_even"] == 6
    assert res_n10["cut_witness_valid"] and res_n10["cut_witness_components"] == 6

    n10_d3_edges = [[4, 0], [4, 1], [5, 0], [5, 1], [5, 2]] + [
        [v, s] for v in range(6, 10) for s in range(4)
    ]
    res_d3 = verify_graph(10, edges=n10_d3_edges, slack=2)
    assert res_d3["d1"] == 2 and res_d3["d2"] == 3

    # 4. Graph6 test
    g6_n, g6_edges = parse_graph6("Dhc")
    assert g6_n == 5 and g6_edges == [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]

    # 5. Exhaustive labeled check on n=4 (2^6 = 64) and n=5 (2^10 = 1024)
    # Labeled connected graphs on n=4: 38; 2-connected: 10 (3 C_4 + 6 K_4-e + 1 K_4);
    # non-traceable connected on n=4: 4 (the 4 stars K_{1,3}).
    # Labeled connected graphs on n=5: 728; non-traceable 2-connected on n=5: 0 (every 2-conn on 5 is traceable!).
    def scan_all_labeled(nv: int) -> Tuple[int, int, int, int]:
        all_pairs = [(i, j) for i in range(nv) for j in range(i + 1, nv)]
        conn_cnt = twoconn_cnt = conn_nt_cnt = tc_nt_cnt = 0
        for bits in range(1 << len(all_pairs)):
            es = [all_pairs[k] for k in range(len(all_pairs)) if (bits >> k) & 1]
            r = verify_graph(nv, edges=es, slack=nv, allow_diam2_for_testing=True)
            if r["connected"]:
                conn_cnt += 1
                if r["non_traceable"]:
                    conn_nt_cnt += 1
                if r["two_connected"]:
                    twoconn_cnt += 1
                    if r["non_traceable"]:
                        tc_nt_cnt += 1
        return conn_cnt, twoconn_cnt, conn_nt_cnt, tc_nt_cnt

    assert scan_all_labeled(4) == (38, 10, 4, 0)
    c5, tc5, nt5, tcnt5 = scan_all_labeled(5)
    assert (c5, tcnt5) == (728, 0) and nt5 > 0 and tc5 > 0

    # 6. Validation rejection tests
    for bad_fn in (
        lambda: validate_graph(4, edges=[[0, 0]]),
        lambda: validate_graph(4, edges=[[0, 4]]),
        lambda: validate_graph(4, edges=[[0, 1], [1, 0]]),
        lambda: validate_graph(4, adj_masks=[0b0011, 0, 0, 0]),
    ):
        try:
            bad_fn()
        except ValueError:
            pass
        else:
            raise AssertionError("Expected ValueError on malformed graph input")

    # 7. Lean 4 emitter sanity check
    lean_txt = format_lean4(5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])
    assert "SimpleGraph (Fin 5)" in lean_txt and "symm" in lean_txt and "loopless" in lean_txt


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Pure-stdlib dual verifier for Written on the Wall II — Conjecture 189"
    )
    parser.add_argument("--input", "-i", type=str, help="Path to JSON graph file (or '-' for stdin)")
    parser.add_argument("--graph6", type=str, help="Graph6 string to verify")
    parser.add_argument("--slack", type=int, default=0, help="Slack s >= 0 (default: 0)")
    parser.add_argument(
        "--allow-diam2-for-testing",
        action="store_true",
        help="Allow diameter >= 2 (for testing K_{2,4} etc.)",
    )
    parser.add_argument(
        "--cut-witness",
        type=str,
        default=None,
        help="Optional JSON list of cut vertices S certifying non-traceability",
    )
    parser.add_argument("--lean", action="store_true", help="Print Lean 4 SimpleGraph definition")
    parser.add_argument("--json", action="store_true", help="Print JSON output only")
    parser.add_argument("--self-test", action="store_true", help="Run built-in self-test suite")
    args = parser.parse_args(argv)

    if args.self_test:
        _run_self_test()
        print("[SELF-TEST PASSED] verifier/verify_189.py passed all dual-invariant checks.")
        return 0

    try:
        cut_witness = json.loads(args.cut_witness) if args.cut_witness else None
        if args.graph6:
            n, edges = parse_graph6(args.graph6)
            res = verify_graph(
                n,
                edges=edges,
                slack=args.slack,
                allow_diam2_for_testing=args.allow_diam2_for_testing,
                cut_witness=cut_witness,
            )
        elif args.input:
            if args.input == "-":
                data = json.load(sys.stdin)
            else:
                with open(args.input, "r", encoding="utf-8") as fh:
                    data = json.load(fh)
            if "graph6" in data and "edges" not in data and "adj_masks" not in data:
                n, edges = parse_graph6(data["graph6"])
                res = verify_graph(
                    n,
                    edges=edges,
                    slack=args.slack,
                    allow_diam2_for_testing=args.allow_diam2_for_testing,
                    cut_witness=cut_witness or data.get("cut_witness"),
                )
            else:
                res = verify_graph(
                    n=data["n"],
                    edges=data.get("edges"),
                    adj_masks=data.get("adj_masks"),
                    slack=args.slack,
                    allow_diam2_for_testing=args.allow_diam2_for_testing,
                    cut_witness=cut_witness or data.get("cut_witness"),
                )
        else:
            parser.print_help()
            return 2
    except Exception as exc:
        print(f"[VERIFIER ERROR] {exc}", file=sys.stderr)
        return 2

    if args.lean or (res["confirmed"] and args.slack == 0):
        res["lean4"] = format_lean4(res["n"], [tuple(e) for e in res["edges"]])

    if args.json:
        print(json.dumps(res, indent=2))
    else:
        status = "CONFIRMED" if res["confirmed"] else "REJECTED"
        print(
            f"[{status}] n={res['n']} m={res['m']} d1={res['d1']} d2={res['d2']} "
            f"diam={res['diameter']} max_even={res['max_dist_even']} rhs={res['h_s_rhs']} "
            f"2conn={res['two_connected']} non_traceable={res['non_traceable']}"
        )
        if not res["confirmed"]:
            print(f"  Reasons: {', '.join(res['reasons'])}")
        if "lean4" in res:
            print("\n-- Lean 4 Definition --")
            print(res["lean4"])

    return 0 if res["confirmed"] else 1


if __name__ == "__main__":
    sys.exit(main())
