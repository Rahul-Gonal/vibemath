#!/usr/bin/env python3
"""
Exact SAT/CEGAR & Cut-Constrained SAT solver for Written on the Wall II — Conjecture 40.

Uses CaDiCaL 1.9.5 (python-sat) coupled with the C++23 bitset oracle (liboracle40.dylib).
"""

from __future__ import annotations

import argparse
import ctypes
import json
import math
import multiprocessing as mp
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LIB = str(REPO_ROOT / "build" / "liboracle40.dylib")
VERIFIER_PATH = str(REPO_ROOT / "verifier" / "verify_40.py")


class OracleLib:
    """Thread/process-local ctypes wrapper around build/liboracle40.dylib."""

    def __init__(self, lib_path: str = DEFAULT_LIB) -> None:
        self.lib_path = lib_path
        self.lib = ctypes.CDLL(lib_path)

        self.lib.find_disconnected_cut.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint64),
        ]
        self.lib.find_disconnected_cut.restype = ctypes.c_int

        self.lib.check_path_cover_lt.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
        ]
        self.lib.check_path_cover_lt.restype = ctypes.c_int

        self.lib.find_induced_forest_ge.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint64),
        ]
        self.lib.find_induced_forest_ge.restype = ctypes.c_int

        self.lib.find_induced_forests_batch.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.c_int,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_uint64),
        ]
        self.lib.find_induced_forests_batch.restype = ctypes.c_int

        self.lib.eval_all_invariants.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_int),
        ]
        self.lib.eval_all_invariants.restype = None

    def find_disconnected_cut(self, adj_arr: Any, n: int) -> Tuple[bool, int]:
        comp_mask = ctypes.c_uint64(0)
        res = self.lib.find_disconnected_cut(adj_arr, n, ctypes.byref(comp_mask))
        return bool(res == 1), int(comp_mask.value)

    def check_path_cover_lt(
        self, adj_arr: Any, n: int, target_p: int
    ) -> Tuple[bool, List[Tuple[int, int]]]:
        edges_buf = (ctypes.c_int * (2 * n))()
        num_edges = ctypes.c_int(0)
        res = self.lib.check_path_cover_lt(
            adj_arr, n, target_p, edges_buf, ctypes.byref(num_edges)
        )
        if res == 0:
            return False, []
        m = int(num_edges.value)
        edges = [(int(edges_buf[2 * i]), int(edges_buf[2 * i + 1])) for i in range(m)]
        return True, edges

    def find_induced_forest_ge(
        self, adj_arr: Any, n: int, target_f: int
    ) -> Tuple[bool, int]:
        forest_mask = ctypes.c_uint64(0)
        res = self.lib.find_induced_forest_ge(
            adj_arr, n, target_f, ctypes.byref(forest_mask)
        )
        return bool(res == 1), int(forest_mask.value)

    def find_induced_forests_batch(
        self, adj_arr: Any, n: int, target_f: int, max_count: int = 8
    ) -> List[int]:
        buf = (ctypes.c_uint64 * max_count)()
        cnt = self.lib.find_induced_forests_batch(adj_arr, n, target_f, max_count, buf)
        return [int(buf[i]) for i in range(cnt)]

    def eval_all(self, adj_arr: Any, n: int) -> Tuple[int, int, int]:
        p_out = ctypes.c_int(0)
        b_out = ctypes.c_int(0)
        f_out = ctypes.c_int(0)
        self.lib.eval_all_invariants(
            adj_arr, n, ctypes.byref(p_out), ctypes.byref(b_out), ctypes.byref(f_out)
        )
        return int(p_out.value), int(b_out.value), int(f_out.value)


def make_edge_indexer(n: int) -> Tuple[Dict[Tuple[int, int], int], List[Tuple[int, int]]]:
    """Map 0 <= u < v < n to 1-based SAT variable IDs 1 .. n*(n-1)//2."""
    edge_to_var: Dict[Tuple[int, int], int] = {}
    var_to_edge: List[Tuple[int, int]] = [(-1, -1)]
    vid = 1
    for u in range(n):
        for v in range(u + 1, n):
            edge_to_var[(u, v)] = vid
            var_to_edge.append((u, v))
            vid += 1
    return edge_to_var, var_to_edge


def encode_bidirectional_degree_counters(
    lits: List[int], top_id: int, clauses: List[List[int]]
) -> Tuple[List[int], int]:
    """
    Exact bidirectional sequential unary counter for lits.
    Returns (ge_vars, new_top_id) where ge_vars[k-1] is true IFF sum(lits) >= k
    for 1 <= k <= len(lits).
    """
    m = len(lits)
    if m == 0:
        return [], top_id

    # prev_row[k-1] represents count >= k after prefix i-1
    prev_row: List[int] = [lits[0]]
    for i in range(1, m):
        x_i = lits[i]
        cur_row: List[int] = []
        for k in range(1, i + 2):
            top_id += 1
            s_ik = top_id
            cur_row.append(s_ik)
            if k == 1:
                # s_ik <-> (prev_1 OR x_i)
                p1 = prev_row[0]
                clauses.append([-p1, s_ik])
                clauses.append([-x_i, s_ik])
                clauses.append([-s_ik, p1, x_i])
            elif k <= i:
                # s_ik <-> (prev_k OR (prev_{k-1} AND x_i))
                pk = prev_row[k - 1]
                pk1 = prev_row[k - 2]
                clauses.append([-pk, s_ik])
                clauses.append([-pk1, -x_i, s_ik])
                clauses.append([-s_ik, pk, pk1])
                clauses.append([-s_ik, pk, x_i])
            else:
                # k == i + 1: s_ik <-> (prev_{k-1} AND x_i)
                pk1 = prev_row[k - 2]
                clauses.append([-pk1, -x_i, s_ik])
                clauses.append([-s_ik, pk1])
                clauses.append([-s_ik, x_i])
        prev_row = cur_row
    return prev_row, top_id


def check_trivially_unsat(n: int, P: int, B: int, x: int, slack: int) -> Optional[str]:
    """Exact star-forest, Gallai-Milgram, and basic feasibility checks."""
    if n < 2 or P < 1 or B < P or B > n:
        return "INVALID_PARAMS"
    if n >= 3 and P >= n - 1:
        return f"TRIVIALLY_UNSAT: connected graph on n={n}>=3 has p(G) <= {n-2} < P={P}"
    if x < (B + 1) // 2 or x > B:
        return "INVALID_X"
    F_max = (P + B + slack) // 2
    # Gallai-Milgram bound: connected G on n >= 2 satisfies alpha(G) >= p(G),
    # so adding 1 vertex outside independent set yields f(G) >= P + 1.
    if F_max < P + 1:
        return f"TRIVIALLY_UNSAT: Gallai-Milgram F_max={F_max} < P+1={P+1}"
    if x < B:
        if x + 1 > F_max:
            return f"TRIVIALLY_UNSAT: star-forest x+1={x+1} > F_max={F_max}"
    else:
        if B + 1 > F_max or (B == n and n >= 2):
            return f"TRIVIALLY_UNSAT: star-forest B+1={B+1} > F_max={F_max} or B==n"
    return None


def build_base_cnf(
    n: int,
    P: int,
    B: int,
    x: int,
    slack: int,
    cut_size: Optional[int] = None,
) -> Tuple[List[List[int]], int, Dict[Tuple[int, int], int], List[Tuple[int, int]]]:
    """
    Construct the SAT CNF for fixed (n, P, B, x, slack) and optional cut_size C.
    """
    edge_to_var, var_to_edge = make_edge_indexer(n)
    top_id = n * (n - 1) // 2
    clauses: List[List[int]] = []

    X = list(range(0, x))
    Y = list(range(x, B))
    Z = list(range(B, n))

    # 1. Witness induced bipartite subgraph X U Y: no edges within X or within Y
    forbidden_edges = set()
    for i in range(len(X)):
        for j in range(i + 1, len(X)):
            u, v = X[i], X[j]
            forbidden_edges.add((u, v))
            clauses.append([-edge_to_var[(u, v)]])
    for i in range(len(Y)):
        for j in range(i + 1, len(Y)):
            u, v = Y[i], Y[j]
            forbidden_edges.add((u, v))
            clauses.append([-edge_to_var[(u, v)]])

    # 2. Minimum degree >= 1 for all vertices (since G is connected on n >= 2)
    for v in range(n):
        nbr_vars = [
            edge_to_var[(min(u, v), max(u, v))]
            for u in range(n)
            if u != v and (min(u, v), max(u, v)) not in forbidden_edges
        ]
        clauses.append(nbr_vars)

    # 3. Sound exact star-forest forced connectivity & cycle constraints when F_max == x + 1:
    # - For any v in Y U Z, if v has 0 neighbors in X and |Y U Z| >= 2, then
    #   X U {u, v} induces a forest of size x + 2 = F_max + 1.
    # - Moreover, every pair u < v in Y U Z forms X U {u, v} of size x + 2 = F_max + 1,
    #   which must contain a cycle: if -e(u,v) then |N(u) cap N(v) cap X| >= 2,
    #   and if e(u,v) then |N(u) cap N(v) cap X| >= 1.
    F_max = (P + B + slack) // 2
    if x + 1 == F_max and (n - x) >= 2 and x >= 1:
        for v in range(x, n):
            clauses.append([edge_to_var[(u, v)] for u in X])
        yz = Y + Z
        for i in range(len(yz)):
            for j in range(i + 1, len(yz)):
                u, v = yz[i], yz[j]
                both_y = (u < B and v < B)
                c_vars: List[int] = []
                for a in X:
                    top_id += 1
                    ca = top_id
                    c_vars.append(ca)
                    clauses.append([-ca, edge_to_var[(a, u)]])
                    clauses.append([-ca, edge_to_var[(a, v)]])
                if both_y:
                    for skip in range(len(X)):
                        clauses.append([c_vars[idx] for idx in range(len(X)) if idx != skip])
                else:
                    euv = edge_to_var[(u, v)]
                    for skip in range(len(X)):
                        clauses.append([euv] + [c_vars[idx] for idx in range(len(X)) if idx != skip])
                    clauses.append([-euv] + c_vars)

    # 4. Exact degree unary counters + block-wise non-decreasing degree symmetry breaking:
    # deg(0) <= ... <= deg(x-1), deg(x) <= ... <= deg(B-1), deg(B) <= ... <= deg(n-1).
    # Plus X <-> Y lexicographic degree tie-break when |X| == |Y|.
    deg_bits: List[List[int]] = [[] for _ in range(n)]
    for block in (X, Y, Z):
        if len(block) <= 1:
            continue
        for v in block:
            lits = [
                edge_to_var[(min(u, v), max(u, v))]
                for u in range(n)
                if u != v and (min(u, v), max(u, v)) not in forbidden_edges
            ]
            ge_vars, top_id = encode_bidirectional_degree_counters(lits, top_id, clauses)
            deg_bits[v] = ge_vars
        for idx in range(len(block) - 1):
            a_bits = deg_bits[block[idx]]
            b_bits = deg_bits[block[idx + 1]]
            common = min(len(a_bits), len(b_bits))
            for k in range(common):
                clauses.append([-a_bits[k], b_bits[k]])
            for k in range(common, len(a_bits)):
                clauses.append([-a_bits[k]])

    # When |X| == |Y| (and |X| >= 2, so deg_bits populated for both), break X <-> Y swap
    # by enforcing deg(X[0]) <= deg(Y[0]) (and lex tie-break across X vs Y).
    if len(X) == len(Y) and len(X) >= 2:
        prev_eq_lits: List[int] = []
        for idx in range(len(X)):
            a_bits = deg_bits[X[idx]]
            b_bits = deg_bits[Y[idx]]
            common = min(len(a_bits), len(b_bits))
            # (prev_eq) => (deg(X[idx]) <= deg(Y[idx]))
            for k in range(common):
                clauses.append(prev_eq_lits + [-a_bits[k], b_bits[k]])
            if idx + 1 < len(X):
                # eq_idx <-> (all k: a_bits[k] <-> b_bits[k])
                top_id += 1
                eq_idx = top_id
                for k in range(common):
                    clauses.append([-eq_idx, -a_bits[k], b_bits[k]])
                    clauses.append([-eq_idx, a_bits[k], -b_bits[k]])
                prev_eq_lits.append(-eq_idx)

    # 5. Cut-Constrained Mode (--cut-size C):
    # Enforce a vertex cut S of size C separating V \ S into K = C + P non-empty parts.
    if cut_size is not None:
        C = cut_size
        K = C + P
        in_S = []
        for _v in range(n):
            top_id += 1
            in_S.append(top_id)

        comp: List[List[int]] = []
        for _v in range(n):
            row = []
            for _k in range(K):
                top_id += 1
                row.append(top_id)
            comp.append(row)

        # Exactly C vertices in S
        eq_card = CardEnc.equals(
            lits=in_S, bound=C, top_id=top_id, encoding=EncType.seqcounter
        )
        clauses.extend(eq_card.clauses)
        top_id = max(top_id, eq_card.nv)

        # Exactly one label per vertex v in {S, C_0, ..., C_{K-1}}
        for v in range(n):
            v_lits = [in_S[v]] + comp[v]
            clauses.append(v_lits)
            for i in range(len(v_lits)):
                for j in range(i + 1, len(v_lits)):
                    clauses.append([-v_lits[i], -v_lits[j]])

        # Every component k in 0..K-1 is non-empty
        for k in range(K):
            clauses.append([comp[v][k] for v in range(n)])

        # Symmetry break component indices: min(C_0) < min(C_1) < ... < min(C_{K-1})
        for k in range(1, K):
            for v in range(n):
                if v < k:
                    clauses.append([-comp[v][k]])
                else:
                    clauses.append([-comp[v][k]] + [comp[u][k - 1] for u in range(v)])

        # No edges between distinct components outside S
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in forbidden_edges:
                    continue
                ev = edge_to_var[(u, v)]
                for k in range(K):
                    clauses.append([-ev, in_S[u], in_S[v], -comp[u][k], comp[v][k]])
                    clauses.append([-ev, in_S[u], in_S[v], comp[u][k], -comp[v][k]])

    return clauses, top_id, edge_to_var, var_to_edge


def verify_with_verifier_subprocess(
    n: int, edges: Sequence[Tuple[int, int]], slack: int
) -> Tuple[bool, Dict[str, Any]]:
    """Invoke independent pure-stdlib verifier/verify_40.py in a subprocess."""
    payload = {"n": n, "edges": [[u, v] for u, v in edges]}
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".json", delete=False, encoding="utf-8"
    ) as tmp:
        json.dump(payload, tmp)
        tmp_path = tmp.name

    try:
        proc = subprocess.run(
            [sys.executable, VERIFIER_PATH, "--json", tmp_path, "--slack", str(slack)],
            capture_output=True,
            text=True,
            check=False,
        )
        out_data: Dict[str, Any] = {}
        if proc.stdout.strip():
            out_data = json.loads(proc.stdout)
        return proc.returncode == 0, out_data
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


def write_confirmed_counterexample(data: Dict[str, Any]) -> Path:
    """Atomically write results/COUNTEREXAMPLE_FOUND.json before announcing."""
    results_dir = REPO_ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    target = results_dir / "COUNTEREXAMPLE_FOUND.json"
    tmp_path = results_dir / f".COUNTEREXAMPLE_FOUND.json.tmp.{os.getpid()}"
    with open(tmp_path, "w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=2)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp_path, target)
    return target


def solve_slice(
    n: int,
    P: int,
    B: int,
    x: int,
    slack: int = 0,
    cut_size: Optional[int] = None,
    timeout_sec: float = 0.0,
    lib_path: str = DEFAULT_LIB,
    collect_blocking_log: bool = False,
    drat_dir: Optional[str] = None,
    oracle: Optional[OracleLib] = None,
) -> Dict[str, Any]:
    """Run exact SAT/CEGAR (or Cut-SAT) for a single (n, P, B, x, slack, cut_size) slice."""
    t0 = time.perf_counter()

    triv = check_trivially_unsat(n, P, B, x, slack)
    if triv is not None:
        return {
            "n": n,
            "P": P,
            "B": B,
            "x": x,
            "slack": slack,
            "cut_size": cut_size,
            "F_max": (P + B + slack) // 2,
            "status": "TRIVIALLY_UNSAT",
            "reason": triv,
            "elapsed_sec": time.perf_counter() - t0,
            "iterations": 0,
            "cuts_cut": 0,
            "cuts_forest": 0,
            "cuts_path": 0,
            "blocking_log": [],
        }

    if cut_size is not None:
        max_c = (n - P) // 2
        if cut_size < 1 or cut_size > max_c:
            return {
                "n": n,
                "P": P,
                "B": B,
                "x": x,
                "slack": slack,
                "cut_size": cut_size,
                "F_max": (P + B + slack) // 2,
                "status": "TRIVIALLY_UNSAT",
                "reason": f"Invalid cut_size={cut_size} outside [1, {max_c}]",
                "elapsed_sec": time.perf_counter() - t0,
                "iterations": 0,
                "cuts_cut": 0,
                "cuts_forest": 0,
                "cuts_path": 0,
                "blocking_log": [],
            }

    if oracle is None:
        oracle = OracleLib(lib_path)

    F_max = (P + B + slack) // 2
    clauses, _top_id, edge_to_var, var_to_edge = build_base_cnf(
        n, P, B, x, slack, cut_size=cut_size
    )
    num_edge_vars = n * (n - 1) // 2

    with_proof = drat_dir is not None
    solver = Cadical195(bootstrap_with=clauses, with_proof=with_proof)

    iterations = 0
    cuts_cut = 0
    cuts_forest = 0
    cuts_path = 0
    blocking_records: List[Dict[str, Any]] = []
    status = "UNSAT"
    witness: Optional[Dict[str, Any]] = None
    drat_path: Optional[str] = None
    adj_arr = (ctypes.c_uint64 * n)()
    deadline = (t0 + timeout_sec) if timeout_sec > 0.0 else None

    try:
        while True:
            if deadline is not None:
                while True:
                    rem = deadline - time.perf_counter()
                    if rem <= 0.0:
                        sat = None
                        break
                    solver.conf_budget(50000)
                    sat = solver.solve_limited()
                    if sat is not None:
                        break
                if sat is None:
                    status = "TIMEOUT"
                    break
            else:
                sat = solver.solve()

            if not sat:
                status = "UNSAT"
                break

            iterations += 1
            model = solver.get_model()
            for i in range(n):
                adj_arr[i] = 0

            edges: List[Tuple[int, int]] = []
            for vid in range(1, num_edge_vars + 1):
                if model[vid - 1] > 0:
                    u, v = var_to_edge[vid]
                    adj_arr[u] |= 1 << v
                    adj_arr[v] |= 1 << u
                    edges.append((u, v))

            # Step 1: Check connectivity
            connected, comp_mask = oracle.find_disconnected_cut(adj_arr, n)
            if not connected:
                comp_verts = [u for u in range(n) if (comp_mask >> u) & 1]
                other_verts = [v for v in range(n) if not ((comp_mask >> v) & 1)]
                cut_clause = [
                    edge_to_var[(min(u, v), max(u, v))]
                    for u in comp_verts
                    for v in other_verts
                ]
                solver.add_clause(cut_clause)
                cuts_cut += 1
                if collect_blocking_log:
                    blocking_records.append(
                        {
                            "n": n,
                            "P": P,
                            "B": B,
                            "x": x,
                            "slack": slack,
                            "F_max": F_max,
                            "cut_size": cut_size,
                            "iter": iterations,
                            "type": "cut",
                            "witness": {
                                "comp_mask": comp_mask,
                                "vertices": comp_verts,
                            },
                            "clause": cut_clause,
                        }
                    )
                continue

            # Step 2: Check induced forest >= F_max + 1 BEFORE path cover
            has_big_forest, forest_mask = oracle.find_induced_forest_ge(
                adj_arr, n, F_max + 1
            )
            if has_big_forest:
                f_verts = [u for u in range(n) if (forest_mask >> u) & 1]
                f_edges = []
                forest_clause = []
                for idx_a in range(len(f_verts)):
                    u = f_verts[idx_a]
                    for idx_b in range(idx_a + 1, len(f_verts)):
                        v = f_verts[idx_b]
                        if (adj_arr[u] >> v) & 1:
                            f_edges.append([u, v])
                        else:
                            forest_clause.append(edge_to_var[(u, v)])
                solver.add_clause(forest_clause)
                cuts_forest += 1
                if collect_blocking_log:
                    blocking_records.append(
                        {
                            "n": n,
                            "P": P,
                            "B": B,
                            "x": x,
                            "slack": slack,
                            "F_max": F_max,
                            "cut_size": cut_size,
                            "iter": iterations,
                            "type": "forest",
                            "witness": {
                                "forest_mask": forest_mask,
                                "vertices": f_verts,
                                "edges": f_edges,
                            },
                            "clause": forest_clause,
                        }
                    )

            # Step 3: Check path cover <= P - 1 (skip in cut-constrained mode)
            # Also check on forest-failing models to push path-cover cuts in parallel!
            has_small_pc = False
            if cut_size is None and P > 1:
                has_small_pc, pc_edges = oracle.check_path_cover_lt(adj_arr, n, P)
                if has_small_pc:
                    pc_clause = [-edge_to_var[(min(u, v), max(u, v))] for u, v in pc_edges]
                    solver.add_clause(pc_clause)
                    cuts_path += 1
                    if collect_blocking_log:
                        blocking_records.append(
                            {
                                "n": n,
                                "P": P,
                                "B": B,
                                "x": x,
                                "slack": slack,
                                "F_max": F_max,
                                "cut_size": cut_size,
                                "iter": iterations,
                                "type": "path_cover",
                                "witness": {
                                    "edges": [[u, v] for u, v in pc_edges],
                                },
                                "clause": pc_clause,
                            }
                        )

            if has_big_forest or has_small_pc:
                continue

            # Step 4: Passed all 3 checks — compute exact invariants and verify independently!
            p_val, b_val, f_val = oracle.eval_all(adj_arr, n)
            actual_slack = 2 * f_val - (p_val + b_val)
            if actual_slack > slack:
                raise RuntimeError(
                    f"Oracle invariant mismatch: expected slack <= {slack}, "
                    f"got p={p_val}, b={b_val}, f={f_val}, slack={actual_slack}"
                )
            ok, ver_res = verify_with_verifier_subprocess(n, edges, slack)
            if not ok:
                raise RuntimeError(
                    f"Independent verifier/verify_40.py rejected witness: {ver_res}"
                )

            status = "SAT"
            witness = {
                "n": n,
                "P": P,
                "B": B,
                "x": x,
                "target_slack": slack,
                "cut_size": cut_size,
                "edges": [[u, v] for u, v in edges],
                "p": p_val,
                "b": b_val,
                "f": f_val,
                "slack": actual_slack,
                "verifier": ver_res,
            }
            if actual_slack <= 0:
                saved = write_confirmed_counterexample(witness)
                print(
                    f"[CONFIRMED COUNTEREXAMPLE] n={n} p={p_val} b={b_val} f={f_val} "
                    f"saved={saved}",
                    flush=True,
                )
            break

        if status == "UNSAT" and drat_dir is not None:
            proof = solver.get_proof()
            os.makedirs(drat_dir, exist_ok=True)
            tag = f"n{n}_P{P}_B{B}_x{x}_s{slack}"
            if cut_size is not None:
                tag += f"_C{cut_size}"
            drat_file = os.path.join(drat_dir, f"proof_{tag}.drat")
            with open(drat_file, "w", encoding="utf-8") as fh:
                for line in proof:
                    fh.write(f"{line}\n")
            drat_path = drat_file
    finally:
        solver.delete()

    res: Dict[str, Any] = {
        "n": n,
        "P": P,
        "B": B,
        "x": x,
        "slack": slack,
        "cut_size": cut_size,
        "F_max": F_max,
        "status": status,
        "elapsed_sec": time.perf_counter() - t0,
        "iterations": iterations,
        "cuts_cut": cuts_cut,
        "cuts_forest": cuts_forest,
        "cuts_path": cuts_path,
        "blocking_log": blocking_records,
    }
    if witness is not None:
        res["witness"] = witness
    if drat_path is not None:
        res["drat_path"] = drat_path
    return res


def enumerate_slices(
    n: int,
    slack: int = 0,
    no_reductions: bool = False,
    P_filter: Optional[int] = None,
    B_filter: Optional[int] = None,
    x_filter: Optional[int] = None,
    cut_size: Optional[int] = None,
    cut_sweep: bool = False,
) -> List[Tuple[int, int, int, int, int, Optional[int]]]:
    """Enumerate all valid (n, P, B, x, slack, cut_size) slice tasks."""
    p_lo = 1 if no_reductions else 2
    p_hi = (n - 1) if no_reductions else (n - 2)
    p_vals = [P_filter] if P_filter is not None else list(range(p_lo, p_hi + 1))

    tasks: List[Tuple[int, int, int, int, int, Optional[int]]] = []
    for P in p_vals:
        if P < 1 or P > n - 1:
            continue
        b_vals = [B_filter] if B_filter is not None else list(range(P, n + 1))
        for B in b_vals:
            if B < P or B > n:
                continue
            x_lo = (B + 1) // 2
            x_vals = [x_filter] if x_filter is not None else list(range(x_lo, B + 1))
            for x in x_vals:
                if check_trivially_unsat(n, P, B, x, slack) is not None:
                    continue
                if cut_sweep:
                    max_c = (n - P) // 2
                    for C in range(1, max_c + 1):
                        tasks.append((n, P, B, x, slack, C))
                elif cut_size is not None:
                    max_c = (n - P) // 2
                    if 1 <= cut_size <= max_c:
                        tasks.append((n, P, B, x, slack, cut_size))
                else:
                    tasks.append((n, P, B, x, slack, None))
    return tasks


_WORKER_ORACLE: Optional[OracleLib] = None
_WORKER_LIB_PATH: str = DEFAULT_LIB


def _init_worker(lib_path: str) -> None:
    global _WORKER_ORACLE, _WORKER_LIB_PATH
    _WORKER_LIB_PATH = lib_path
    _WORKER_ORACLE = OracleLib(lib_path)


def _run_worker_task(
    arg: Tuple[int, int, int, int, int, Optional[int], float, bool, Optional[str]]
) -> Dict[str, Any]:
    n, P, B, x, slack, cut_size, timeout_sec, collect_log, drat_dir = arg
    return solve_slice(
        n=n,
        P=P,
        B=B,
        x=x,
        slack=slack,
        cut_size=cut_size,
        timeout_sec=timeout_sec,
        lib_path=_WORKER_LIB_PATH,
        collect_blocking_log=collect_log,
        drat_dir=drat_dir,
        oracle=_WORKER_ORACLE,
    )


def run_sweep(
    n_min: int,
    n_max: int,
    slack: int = 0,
    no_reductions: bool = False,
    P_filter: Optional[int] = None,
    B_filter: Optional[int] = None,
    x_filter: Optional[int] = None,
    cut_size: Optional[int] = None,
    cut_sweep: bool = False,
    workers: int = 1,
    timeout_sec: float = 0.0,
    lib_path: str = DEFAULT_LIB,
    blocking_log_path: Optional[str] = None,
    drat_dir: Optional[str] = None,
    verbose: bool = True,
) -> Dict[str, Any]:
    """Run SAT/CEGAR across n in [n_min, n_max] with optional multiprocessing."""
    t_start = time.perf_counter()
    collect_log = blocking_log_path is not None

    all_tasks: List[Tuple[int, int, int, int, int, Optional[int]]] = []
    for n in range(n_min, n_max + 1):
        all_tasks.extend(
            enumerate_slices(
                n=n,
                slack=slack,
                no_reductions=no_reductions,
                P_filter=P_filter,
                B_filter=B_filter,
                x_filter=x_filter,
                cut_size=cut_size,
                cut_sweep=cut_sweep,
            )
        )

    worker_args = [
        (n, P, B, x, s, c, timeout_sec, collect_log, drat_dir)
        for (n, P, B, x, s, c) in all_tasks
    ]

    results: List[Dict[str, Any]] = []
    if workers <= 1 or len(worker_args) <= 1:
        oracle = OracleLib(lib_path)
        for item in worker_args:
            n, P, B, x, s, c, to, cl, dd = item
            res = solve_slice(
                n=n,
                P=P,
                B=B,
                x=x,
                slack=s,
                cut_size=c,
                timeout_sec=to,
                lib_path=lib_path,
                collect_blocking_log=cl,
                drat_dir=dd,
                oracle=oracle,
            )
            results.append(res)
    else:
        with mp.Pool(processes=workers, initializer=_init_worker, initargs=(lib_path,)) as pool:
            for n in range(n_min, n_max + 1):
                n_all = [item for item in worker_args if item[0] == n]
                # Even-sum (P + B + slack) slices subsume odd-sum (P, B + 1, slack) slices
                # whenever B + 1 <= n and (P, B, cut_size) is UNSAT. Run even-sum slices
                # first when sweeping all B without B_filter.
                if B_filter is None:
                    even_args = [it for it in n_all if (it[1] + it[2] + it[4]) % 2 == 0]
                    odd_args = [it for it in n_all if (it[1] + it[2] + it[4]) % 2 == 1]
                else:
                    even_args = n_all
                    odd_args = []

                even_args.sort(
                    key=lambda it: (
                        abs(it[1] - n * 0.55) + abs(it[2] - n * 0.78),
                        it[1],
                        it[2],
                    )
                )
                n_res: List[Dict[str, Any]] = []
                for idx_done, res in enumerate(pool.imap_unordered(_run_worker_task, even_args), 1):
                    n_res.append(res)
                    if verbose and res["elapsed_sec"] >= 2.0:
                        print(
                            f"  [slice n={n}] P={res['P']} B={res['B']} x={res['x']} "
                            f"C={res['cut_size']} F_max={res['F_max']} {res['status']} "
                            f"iters={res['iterations']} ({res['elapsed_sec']:.2f}s) "
                            f"[{idx_done}/{len(even_args)}]",
                            flush=True,
                        )

                # Check which (P, B_even, cut_size) tuples were completely UNSAT
                unsat_pbc = set()
                by_pbc: Dict[Tuple[int, int, Optional[int]], List[Dict[str, Any]]] = {}
                for r in n_res:
                    by_pbc.setdefault((r["P"], r["B"], r["cut_size"]), []).append(r)
                for key_pbc, lst in by_pbc.items():
                    if all(r["status"] in ("UNSAT", "TRIVIALLY_UNSAT") for r in lst):
                        unsat_pbc.add(key_pbc)

                run_odd = []
                for it in odd_args:
                    _, P_i, B_i, x_i, s_i, c_i, _, _, _ = it
                    if B_i - 1 >= P_i and (P_i, B_i - 1, c_i) in unsat_pbc:
                        n_res.append(
                            {
                                "n": n,
                                "P": P_i,
                                "B": B_i,
                                "x": x_i,
                                "slack": s_i,
                                "cut_size": c_i,
                                "F_max": (P_i + B_i + s_i) // 2,
                                "status": "UNSAT",
                                "reason": f"SUBSUMED_BY_B={B_i-1}",
                                "elapsed_sec": 0.0,
                                "iterations": 0,
                                "cuts_cut": 0,
                                "cuts_forest": 0,
                                "cuts_path": 0,
                                "blocking_log": [],
                            }
                        )
                    else:
                        run_odd.append(it)

                if run_odd:
                    for res in pool.imap_unordered(_run_worker_task, run_odd):
                        n_res.append(res)

                results.extend(n_res)
                if verbose:
                    n_sat = sum(1 for r in n_res if r["status"] == "SAT")
                    n_to = sum(1 for r in n_res if r["status"] == "TIMEOUT")
                    n_unsat = sum(1 for r in n_res if r["status"] == "UNSAT")
                    n_iters = sum(r["iterations"] for r in n_res)
                    n_time = sum(r["elapsed_sec"] for r in n_res)
                    out_s = "SAT" if n_sat > 0 else ("TIMEOUT_PARTIAL" if n_to > 0 else "UNSAT")
                    print(
                        f"[cegar] n={n} slack={slack} cut_mode={'sweep' if cut_sweep else cut_size}: "
                        f"slices={len(n_res)} UNSAT={n_unsat} SAT={n_sat} TIMEOUT={n_to} "
                        f"iters={n_iters} cpu={n_time:.3f}s outcome={out_s}",
                        flush=True,
                    )

    results.sort(key=lambda r: (r["n"], r["P"], r["B"], r["x"], r["cut_size"] or 0))

    if blocking_log_path is not None:
        os.makedirs(os.path.dirname(os.path.abspath(blocking_log_path)), exist_ok=True)
        with open(blocking_log_path, "w", encoding="utf-8") as fh:
            for r in results:
                for rec in r.get("blocking_log", []):
                    fh.write(json.dumps(rec) + "\n")

    sat_witnesses = [r["witness"] for r in results if r["status"] == "SAT" and "witness" in r]
    timeouts = [r for r in results if r["status"] == "TIMEOUT"]
    unsat_count = sum(1 for r in results if r["status"] == "UNSAT")
    sat_count = sum(1 for r in results if r["status"] == "SAT")
    total_iters = sum(r["iterations"] for r in results)

    summary_per_n: Dict[int, Dict[str, Any]] = {}
    for n in range(n_min, n_max + 1):
        sub = [r for r in results if r["n"] == n]
        n_sat = sum(1 for r in sub if r["status"] == "SAT")
        n_to = sum(1 for r in sub if r["status"] == "TIMEOUT")
        n_unsat = sum(1 for r in sub if r["status"] == "UNSAT")
        n_iters = sum(r["iterations"] for r in sub)
        n_time = sum(r["elapsed_sec"] for r in sub)
        if n_sat > 0:
            outcome = "SAT"
        elif n_to > 0:
            outcome = "TIMEOUT_PARTIAL"
        else:
            outcome = "UNSAT"
        summary_per_n[n] = {
            "n": n,
            "slices": len(sub),
            "unsat": n_unsat,
            "sat": n_sat,
            "timeout": n_to,
            "iterations": n_iters,
            "cpu_sec": n_time,
            "outcome": outcome,
        }
        if verbose and (workers <= 1 or len(worker_args) <= 1):
            print(
                f"[cegar] n={n} slack={slack} cut_mode={'sweep' if cut_sweep else cut_size}: "
                f"slices={len(sub)} UNSAT={n_unsat} SAT={n_sat} TIMEOUT={n_to} "
                f"iters={n_iters} cpu={n_time:.3f}s outcome={outcome}",
                flush=True,
            )

    # Strip large blocking_log arrays from returned summary
    compact_slices = []
    for r in results:
        cr = dict(r)
        cr["blocking_records"] = len(cr.pop("blocking_log", []))
        compact_slices.append(cr)

    return {
        "n_min": n_min,
        "n_max": n_max,
        "slack": slack,
        "no_reductions": no_reductions,
        "cut_size": cut_size,
        "cut_sweep": cut_sweep,
        "workers": workers,
        "timeout_sec": timeout_sec,
        "wall_sec": time.perf_counter() - t_start,
        "total_slices": len(results),
        "unsat_count": unsat_count,
        "sat_count": sat_count,
        "timeout_count": len(timeouts),
        "total_iterations": total_iters,
        "per_n": summary_per_n,
        "witnesses": sat_witnesses,
        "slices": compact_slices,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact SAT/CEGAR & Cut-Constrained SAT solver for WoW II Conjecture 40."
    )
    parser.add_argument("--n", type=int, help="Single vertex count n")
    parser.add_argument("--n-min", type=int, help="Minimum n for sweep")
    parser.add_argument("--n-max", type=int, help="Maximum n for sweep")
    parser.add_argument("--P", type=int, help="Fix target path cover lower bound P")
    parser.add_argument("--B", type=int, help="Fix target bipartite lower bound B")
    parser.add_argument("--x", type=int, help="Fix larger bipartite part size x")
    parser.add_argument("--slack", type=int, default=0, help="Target slack s (default: 0)")
    parser.add_argument(
        "--no-reductions",
        action="store_true",
        help="Include P=1 and P=n-1 (disable traceable reduction)",
    )
    parser.add_argument("--cut-size", type=int, help="Enforce cut S of size C")
    parser.add_argument(
        "--cut-sweep",
        action="store_true",
        help="Sweep all valid cut sizes 1 <= C <= (n - P) // 2",
    )
    parser.add_argument("--workers", type=int, default=1, help="Parallel worker processes")
    parser.add_argument(
        "--timeout", type=float, default=0.0, help="Per-slice timeout in seconds (0=none)"
    )
    parser.add_argument("--blocking-log", type=str, help="Write JSONL blocking log to path")
    parser.add_argument("--drat-dir", type=str, help="Write DRAT proofs on UNSAT to directory")
    parser.add_argument("--lib", type=str, default=DEFAULT_LIB, help="Path to oracle shared library")
    parser.add_argument("--out-json", type=str, help="Write run summary JSON to path")
    parser.add_argument("--quiet", action="store_true", help="Suppress per-n progress prints")
    args = parser.parse_args(argv)

    if args.n is not None:
        n_min = n_max = args.n
    elif args.n_min is not None and args.n_max is not None:
        n_min, n_max = args.n_min, args.n_max
    else:
        parser.error("Provide --n <N> or --n-min <A> --n-max <B>")
        return 2

    summary = run_sweep(
        n_min=n_min,
        n_max=n_max,
        slack=args.slack,
        no_reductions=args.no_reductions,
        P_filter=args.P,
        B_filter=args.B,
        x_filter=args.x,
        cut_size=args.cut_size,
        cut_sweep=args.cut_sweep,
        workers=args.workers,
        timeout_sec=args.timeout,
        lib_path=args.lib,
        blocking_log_path=args.blocking_log,
        drat_dir=args.drat_dir,
        verbose=not args.quiet,
    )

    if args.out_json:
        os.makedirs(os.path.dirname(os.path.abspath(args.out_json)), exist_ok=True)
        with open(args.out_json, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2)

    if not args.quiet:
        print(
            f"[cegar] total_wall={summary['wall_sec']:.3f}s "
            f"slices={summary['total_slices']} UNSAT={summary['unsat_count']} "
            f"SAT={summary['sat_count']} TIMEOUT={summary['timeout_count']}",
            flush=True,
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
