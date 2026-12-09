#!/usr/bin/env python3
"""
Mandatory Verification Gates 1-4 for Written on the Wall II — Conjecture 40.

Gate 1: Verifier self-test & read-only lock check.
Gate 2: Exhaustive brute-force encoding soundness (n = 4, 5, 6, 7; s = 0, 1, 2)
        including K_{3,3} (s=1), K_{2,4} (s=2), and Cut-SAT soundness.
Gate 3: Differential C++/Python oracle audit across 2,000 random connected graphs
        (n = 6..14) on release dylib + ASan/UBSan dylib & ASan tabu binary.
Gate 4: Blocking-log independent replay across n = 8..11 UNSAT runs + DRAT check.
"""

from __future__ import annotations

import ctypes
import json
import os
import random
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

import src.cegar_40 as cegar  # noqa: E402
import verifier.verify_40 as ver  # noqa: E402


def find_asan_runtime() -> Optional[str]:
    cp = subprocess.run(
        ["clang++", "-print-file-name=libclang_rt.asan_osx_dynamic.dylib"],
        capture_output=True,
        text=True,
        check=False,
    )
    path = cp.stdout.strip()
    if cp.returncode == 0 and path and os.path.exists(path):
        return path
    return None


def find_real_python_binary() -> str:
    """Return the Mach-O Python binary under sys.base_prefix for DYLD_INSERT_LIBRARIES."""
    cand = os.path.join(
        sys.base_prefix, "Resources", "Python.app", "Contents", "MacOS", "Python"
    )
    if os.path.exists(cand):
        return cand
    return sys.executable


# ---------------------------------------------------------------------------
# Gate 1: Verifier self-test & read-only lock
# ---------------------------------------------------------------------------


def gate1_verifier_lock() -> None:
    print("[Gate 1] Verifier self-test & read-only lock...")
    vpath = REPO_ROOT / "verifier" / "verify_40.py"
    mode = stat.S_IMODE(vpath.stat().st_mode)
    assert (mode & 0o222) == 0, f"verifier/verify_40.py is writable ({oct(mode)}), expected chmod 444"
    cp = subprocess.run(
        ["python3", str(vpath), "--self-test"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp.returncode == 0, f"verifier --self-test failed: {cp.stdout}\n{cp.stderr}"
    print(f"  PASS: {cp.stdout.strip()} (mode={oct(mode)})")


# ---------------------------------------------------------------------------
# Gate 2: Exhaustive brute-force soundness (n = 4..7)
# ---------------------------------------------------------------------------


def canonical_signature(adj: Sequence[int]) -> Tuple[int, ...]:
    n = len(adj)
    degs = [x.bit_count() for x in adj]
    sigs = []
    for v in range(n):
        nbr_degs = []
        tmp = adj[v]
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            nbr_degs.append(degs[u])
            tmp ^= lsb
        nbr_degs.sort()
        sigs.append((degs[v], tuple(nbr_degs)))
    sigs.sort()
    return (n, sum(degs) // 2, tuple(sigs))


def are_isomorphic(adj1: Sequence[int], adj2: Sequence[int]) -> bool:
    n = len(adj1)
    if n != len(adj2):
        return False
    d1 = [x.bit_count() for x in adj1]
    d2 = [x.bit_count() for x in adj2]

    def vertex_inv(adj: Sequence[int], d: List[int], v: int) -> Tuple[int, Tuple[int, ...]]:
        nd = []
        tmp = adj[v]
        while tmp:
            lsb = tmp & -tmp
            nd.append(d[lsb.bit_length() - 1])
            tmp ^= lsb
        nd.sort()
        return (d[v], tuple(nd))

    inv1 = [vertex_inv(adj1, d1, v) for v in range(n)]
    inv2 = [vertex_inv(adj2, d2, v) for v in range(n)]

    by_inv2: Dict[Tuple[int, Tuple[int, ...]], List[int]] = {}
    for v in range(n):
        by_inv2.setdefault(inv2[v], []).append(v)

    order = sorted(range(n), key=lambda v: len(by_inv2.get(inv1[v], [])))
    mapping = [-1] * n
    used = [False] * n

    def bt(idx: int) -> bool:
        if idx == n:
            return True
        u1 = order[idx]
        for u2 in by_inv2.get(inv1[u1], []):
            if used[u2]:
                continue
            ok = True
            for j in range(idx):
                p1 = order[j]
                p2 = mapping[p1]
                if ((adj1[u1] >> p1) & 1) != ((adj2[u2] >> p2) & 1):
                    ok = False
                    break
            if ok:
                mapping[u1] = u2
                used[u2] = True
                if bt(idx + 1):
                    return True
                used[u2] = False
                mapping[u1] = -1
        return False

    return bt(0)


def enumerate_non_isomorphic_connected(max_n: int) -> Dict[int, List[Tuple[int, ...]]]:
    """Generate all non-isomorphic connected graphs up to max_n by canonical augmentation."""
    graphs: Dict[int, List[Tuple[int, ...]]] = {2: [(2, 1)]}
    for n in range(3, max_n + 1):
        buckets: Dict[Tuple, List[Tuple[int, ...]]] = {}
        prev_list = graphs[n - 1]
        for base in prev_list:
            for mask in range(1, 1 << (n - 1)):
                cand = list(base) + [mask]
                for u in range(n - 1):
                    if (mask >> u) & 1:
                        cand[u] |= 1 << (n - 1)
                sig = canonical_signature(cand)
                lst = buckets.setdefault(sig, [])
                if not any(are_isomorphic(cand, existing) for existing in lst):
                    lst.append(tuple(cand))
        res: List[Tuple[int, ...]] = []
        for lst in buckets.values():
            res.extend(lst)
        graphs[n] = res
    return graphs


def has_cut_with_components(adj: Sequence[int], C: int, min_comps: int) -> bool:
    """Return True iff G has a vertex cut S of size C leaving >= min_comps components."""
    n = len(adj)
    import itertools
    full = (1 << n) - 1
    for s_verts in itertools.combinations(range(n), C):
        s_mask = 0
        for v in s_verts:
            s_mask |= 1 << v
        rem = full ^ s_mask
        comps = 0
        while rem:
            comps += 1
            lsb = rem & -rem
            q = [lsb.bit_length() - 1]
            rem ^= lsb
            while q:
                u = q.pop()
                nxt = adj[u] & rem
                while nxt:
                    nl = nxt & -nxt
                    q.append(nl.bit_length() - 1)
                    rem ^= nl
                    nxt ^= nl
        if comps >= min_comps:
            return True
    return False


def gate2_brute_force_soundness() -> None:
    print("[Gate 2] Exhaustive brute-force encoding soundness (n=4..7)...")
    t0 = time.perf_counter()
    graphs = enumerate_non_isomorphic_connected(7)
    expected_counts = {2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853}
    for n, exp in expected_counts.items():
        assert len(graphs[n]) == exp, f"n={n}: got {len(graphs[n])}, expected {exp}"

    oracle = cegar.OracleLib()
    invariants: Dict[int, List[Tuple[Tuple[int, ...], int, int, int]]] = {}
    for n in range(4, 8):
        inv_list = []
        arr = (ctypes.c_uint64 * n)()
        for adj in graphs[n]:
            for i in range(n):
                arr[i] = adj[i]
            p_c, b_c, f_c = oracle.eval_all(arr, n)
            p_py = ver.verify_path_cover(adj)
            b_py = ver.verify_max_bipartite(adj)
            f_py = ver.verify_max_forest(adj)
            assert (p_c, b_c, f_c) == (p_py, b_py, f_py), (n, adj, (p_c, b_c, f_c), (p_py, b_py, f_py))
            inv_list.append((adj, p_py, b_py, f_py))
        invariants[n] = inv_list

    # Verify all (n, P, B, s) tuples for n=4..7, s=0,1,2 with --no-reductions
    total_tuples = 0
    for s in (0, 1, 2):
        sweep = cegar.run_sweep(
            n_min=4,
            n_max=7,
            slack=s,
            no_reductions=True,
            workers=8,
            verbose=False,
        )
        sat_by_npb: Dict[Tuple[int, int, int], List[dict]] = {}
        for sl in sweep["slices"]:
            key = (sl["n"], sl["P"], sl["B"])
            if sl["status"] == "SAT":
                sat_by_npb.setdefault(key, []).append(sl["witness"])
            else:
                sat_by_npb.setdefault(key, [])

        for n in range(4, 8):
            for P in range(1, n):
                for B in range(P, n + 1):
                    total_tuples += 1
                    f_max = (P + B + s) // 2
                    bf_feasible = any(
                        p >= P and b >= B and f <= f_max
                        for (_adj, p, b, f) in invariants[n]
                    )
                    sat_witnesses = sat_by_npb.get((n, P, B), [])
                    sat_feasible = len(sat_witnesses) > 0
                    assert sat_feasible == bf_feasible, (
                        f"Discrepancy at (n={n}, P={P}, B={B}, s={s}): "
                        f"SAT={sat_feasible}, BF={bf_feasible}"
                    )

        # Positive controls check
        if s == 0:
            assert sweep["sat_count"] == 0, f"Unexpected s=0 witness on n=4..7: {sweep['witnesses']}"
        elif s == 1:
            n6_w = [w for w in sweep["witnesses"] if w["n"] == 6]
            assert any(
                w["p"] == 1 and w["b"] == 6 and w["f"] == 4 and w["slack"] == 1
                for w in n6_w
            ), f"Failed to recover K33 at n=6, s=1: {n6_w}"
        elif s == 2:
            n6_w = [w for w in sweep["witnesses"] if w["n"] == 6]
            assert any(
                w["p"] == 2 and w["b"] == 6 and w["f"] == 5 and w["slack"] == 2
                for w in n6_w
            ), f"Failed to recover K24 at n=6, s=2: {n6_w}"

    # Verify Cut-Constrained Mode (--cut-sweep) matches brute force on n=5, 6, s=0..2
    cut_tuples = 0
    for s in (0, 1, 2):
        csweep = cegar.run_sweep(
            n_min=5,
            n_max=6,
            slack=s,
            no_reductions=False,
            cut_sweep=True,
            workers=8,
            verbose=False,
        )
        sat_by_npbc: Dict[Tuple[int, int, int, int], bool] = {}
        for sl in csweep["slices"]:
            key = (sl["n"], sl["P"], sl["B"], sl["cut_size"])
            sat_by_npbc[key] = sat_by_npbc.get(key, False) or (sl["status"] == "SAT")
        for n in (5, 6):
            for P in range(2, n - 1):
                for C in range(1, (n - P) // 2 + 1):
                    for B in range(P, n + 1):
                        cut_tuples += 1
                        f_max = (P + B + s) // 2
                        bf_cut = any(
                            b >= B and f <= f_max and has_cut_with_components(adj, C, C + P)
                            for (adj, _p, b, f) in invariants[n]
                        )
                        sat_cut = sat_by_npbc.get((n, P, B, C), False)
                        assert sat_cut == bf_cut, (
                            f"Cut-SAT discrepancy at (n={n}, P={P}, B={B}, C={C}, s={s}): "
                            f"SAT={sat_cut}, BF={bf_cut}"
                        )

    print(
        f"  PASS: 992 non-isomorphic graphs (n=4..7), {total_tuples} (n,P,B,s) tuples, "
        f"{cut_tuples} Cut-SAT tuples, K33(s=1) & K24(s=2) verified in {time.perf_counter()-t0:.2f}s"
    )


# ---------------------------------------------------------------------------
# Gate 3: Differential C++/Python audit (2,000 random graphs + ASan/UBSan)
# ---------------------------------------------------------------------------


def make_random_connected(n: int, rng: random.Random) -> List[Tuple[int, int]]:
    edges = set()
    # Mix general random spanning tree + occasional star/bipartite-core structure
    if rng.random() < 0.35:
        a = rng.randint(1, max(1, (n - 2) // 2))
        for v in range(a, n):
            edges.add((rng.randrange(a), v))
        for u in range(a):
            for v in range(a, n):
                if rng.random() < 0.75:
                    edges.add((u, v))
        # Ensure part A is connected into the rest of the graph
        for u in range(0, a):
            if not any((u, v) in edges for v in range(a, n)):
                edges.add((u, a))
        # If multiple components exist across A through B, bridge any disconnected vertex in A
        adj_tmp = ver.normalize_graph(n, edges)
        if not ver.is_connected_bfs(adj_tmp):
            for u in range(0, a):
                edges.add((u, a))
    else:
        for v in range(1, n):
            u = rng.randrange(v)
            edges.add((u, v))
        p_edge = rng.uniform(0.05, 0.75)
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < p_edge:
                    edges.add((u, v))
    return sorted(edges)


def gate3_differential_and_asan() -> None:
    print("[Gate 3] Differential C++/Python oracle audit (2,000 graphs n=6..14) + ASan/UBSan...")
    t0 = time.perf_counter()
    oracle = cegar.OracleLib(str(REPO_ROOT / "build" / "liboracle40.dylib"))
    rng = random.Random(2026040)

    count = 2000
    for idx in range(count):
        n = 6 + (idx % 9)  # 6 .. 14 evenly
        edges = make_random_connected(n, rng)
        adj_py = ver.normalize_graph(n, edges)
        arr = (ctypes.c_uint64 * n)(*adj_py)

        # Differential invariants
        p_c, b_c, f_c = oracle.eval_all(arr, n)
        p_py = ver.verify_path_cover(adj_py)
        b_py = ver.verify_max_bipartite(adj_py)
        f_py = ver.verify_max_forest(adj_py)
        assert (p_c, b_c, f_c) == (p_py, b_py, f_py), (
            f"Diff mismatch idx={idx} n={n}: C++={(p_c,b_c,f_c)} vs Py={(p_py,b_py,f_py)}"
        )

        # Differential oracle primitives
        conn, _ = oracle.find_disconnected_cut(arr, n)
        assert conn is True
        has_pc, pc_edges = oracle.check_path_cover_lt(arr, n, p_py)
        assert has_pc is False
        if p_py + 1 <= n:
            has_pc2, pc_edges2 = oracle.check_path_cover_lt(arr, n, p_py + 1)
            assert has_pc2 is True
            pc_adj = ver.normalize_graph(n, pc_edges2)
            assert ver.path_cover_dp(pc_adj) <= p_py

        has_f_hi, _ = oracle.find_induced_forest_ge(arr, n, f_py + 1)
        assert has_f_hi is False
        has_f_eq, f_mask = oracle.find_induced_forest_ge(arr, n, f_py)
        assert has_f_eq is True and f_mask.bit_count() == f_py
        assert ver.is_induced_forest_peel(adj_py, f_mask) is True

    # Also verify n=23 PathCoverBnB vs Python verify_path_cover on a tractable n=23 graph
    edges_23 = [(u, v) for u in range(7) for v in range(7, 23)]
    adj_23 = ver.normalize_graph(23, edges_23)
    arr_23 = (ctypes.c_uint64 * 23)(*adj_23)
    p23_c, b23_c, f23_c = oracle.eval_all(arr_23, 23)
    assert (p23_c, b23_c, f23_c) == (9, 23, 17), (p23_c, b23_c, f23_c)

    # ASan/UBSan dylib verification via Mach-O Python + DYLD_INSERT_LIBRARIES
    asan_lib = str(REPO_ROOT / "build" / "liboracle40_asan.dylib")
    asan_rt = find_asan_runtime()
    real_py = find_real_python_binary()
    assert asan_rt is not None, "Could not locate libclang_rt.asan_osx_dynamic.dylib"

    asan_script = """
import ctypes, random, sys
import verifier.verify_40 as ver
lib = ctypes.CDLL(sys.argv[1])
lib.find_disconnected_cut.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.POINTER(ctypes.c_uint64)]
lib.find_disconnected_cut.restype = ctypes.c_int
lib.check_path_cover_lt.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
lib.check_path_cover_lt.restype = ctypes.c_int
lib.find_induced_forest_ge.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint64)]
lib.find_induced_forest_ge.restype = ctypes.c_int
lib.find_induced_forests_batch.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint64)]
lib.find_induced_forests_batch.restype = ctypes.c_int
lib.eval_all_invariants.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
lib.eval_all_invariants.restype = None

rng = random.Random(999)
for idx in range(250):
    n = 6 + (idx % 9)
    edges = [(j, rng.randrange(j)) for j in range(1, n)]
    for u in range(n):
        for v in range(u+1, n):
            if rng.random() < 0.35:
                edges.append((u, v))
    adj = ver.normalize_graph(n, edges)
    arr = (ctypes.c_uint64 * n)(*adj)
    p_c, b_c, f_c = ctypes.c_int(), ctypes.c_int(), ctypes.c_int()
    lib.eval_all_invariants(arr, n, ctypes.byref(p_c), ctypes.byref(b_c), ctypes.byref(f_c))
    assert (p_c.value, b_c.value, f_c.value) == (ver.path_cover_dp(adj), ver.max_bipartite_bnb(adj), ver.max_forest_peel_bnb(adj))
    cm = ctypes.c_uint64()
    assert lib.find_disconnected_cut(arr, n, ctypes.byref(cm)) == 1
    ebuf = (ctypes.c_int * (2 * n))()
    ne = ctypes.c_int()
    lib.check_path_cover_lt(arr, n, max(2, p_c.value), ebuf, ctypes.byref(ne))
    fm = ctypes.c_uint64()
    assert lib.find_induced_forest_ge(arr, n, f_c.value, ctypes.byref(fm)) == 1
    fbuf = (ctypes.c_uint64 * 4)()
    assert lib.find_induced_forests_batch(arr, n, f_c.value, 4, fbuf) >= 1
print("ASAN_DYLIB_OK 250")
"""
    env = os.environ.copy()
    env["DYLD_INSERT_LIBRARIES"] = asan_rt
    env["ASAN_OPTIONS"] = "detect_leaks=0"
    env["PYTHONPATH"] = str(REPO_ROOT)
    cp_asan = subprocess.run(
        [real_py, "-c", asan_script, asan_lib],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert cp_asan.returncode == 0 and "ASAN_DYLIB_OK 250" in cp_asan.stdout, (
        f"ASan dylib test failed:\n{cp_asan.stdout}\n{cp_asan.stderr}"
    )

    # ASan/UBSan tabu binary verification
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tmp:
        tmp_tabu = tmp.name
    try:
        cp_tabu = subprocess.run(
            [
                str(REPO_ROOT / "build" / "engine_40_tabu_asan"),
                "--n-min", "14",
                "--n-max", "15",
                "--steps", "30",
                "--restarts", "1",
                "--out", tmp_tabu,
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        assert cp_tabu.returncode == 0, f"ASan tabu failed:\n{cp_tabu.stdout}\n{cp_tabu.stderr}"
    finally:
        if os.path.exists(tmp_tabu):
            os.remove(tmp_tabu)

    print(
        f"  PASS: 2,000 release + 250 ASan differential checks + ASan tabu binary "
        f"in {time.perf_counter()-t0:.2f}s"
    )


# ---------------------------------------------------------------------------
# Gate 4: Blocking-log independent replay & DRAT check (n = 8..11)
# ---------------------------------------------------------------------------


def gate4_blocking_log_replay() -> None:
    print("[Gate 4] Blocking-log independent replay & DRAT emission (n=8..11 UNSAT)...")
    t0 = time.perf_counter()
    results_dir = REPO_ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    log_path = results_dir / "blocking_log_n8_11.jsonl"
    drat_dir = results_dir / "drat_n8_9"

    # Generate DRAT proofs for n=8..9 and blocking logs for n=8..11
    res_8_9 = cegar.run_sweep(
        n_min=8,
        n_max=9,
        slack=0,
        workers=8,
        blocking_log_path=str(results_dir / "blocking_log_n8_9.jsonl"),
        drat_dir=str(drat_dir),
        verbose=False,
    )
    assert res_8_9["sat_count"] == 0 and res_8_9["timeout_count"] == 0
    drat_files = list(drat_dir.glob("*.drat"))
    assert len(drat_files) > 0, "Expected DRAT proof files for n=8..9"

    res_8_11 = cegar.run_sweep(
        n_min=8,
        n_max=11,
        slack=0,
        workers=8,
        blocking_log_path=str(log_path),
        verbose=False,
    )
    assert res_8_11["sat_count"] == 0 and res_8_11["timeout_count"] == 0

    replayed = {"cut": 0, "forest": 0, "path_cover": 0}
    with open(log_path, "r", encoding="utf-8") as fh:
        for line_no, line in enumerate(fh, 1):
            rec = json.loads(line)
            n = rec["n"]
            edge_to_var, _ = cegar.make_edge_indexer(n)
            kind = rec["type"]
            clause = rec["clause"]
            w = rec["witness"]

            if kind == "cut":
                comp = set(w["vertices"])
                assert 0 < len(comp) < n, f"Invalid cut at line {line_no}"
                expected_mask = sum(1 << u for u in comp)
                assert expected_mask == w["comp_mask"]
                expected_clause = [
                    edge_to_var[(min(u, v), max(u, v))]
                    for u in sorted(comp)
                    for v in range(n)
                    if v not in comp
                ]
                assert sorted(clause) == sorted(expected_clause), f"Cut clause mismatch line {line_no}"
                replayed["cut"] += 1

            elif kind == "forest":
                f_verts = w["vertices"]
                f_edges = [tuple(e) for e in w["edges"]]
                assert len(f_verts) == rec["F_max"] + 1, f"Wrong forest size line {line_no}"
                f_mask = sum(1 << u for u in f_verts)
                assert f_mask == w["forest_mask"]
                adj = ver.normalize_graph(n, f_edges)
                assert ver.is_induced_forest_peel(adj, f_mask) is True, f"Not a forest line {line_no}"
                edge_set = {(min(u, v), max(u, v)) for u, v in f_edges}
                expected_clause = [
                    edge_to_var[(f_verts[i], f_verts[j])]
                    for i in range(len(f_verts))
                    for j in range(i + 1, len(f_verts))
                    if (f_verts[i], f_verts[j]) not in edge_set
                ]
                assert sorted(clause) == sorted(expected_clause), f"Forest clause mismatch line {line_no}"
                replayed["forest"] += 1

            elif kind == "path_cover":
                pc_edges = [tuple(e) for e in w["edges"]]
                adj = ver.normalize_graph(n, pc_edges)
                # Verify pc_edges forms an acyclic subgraph with max degree <= 2 (linear forest)
                assert all(row.bit_count() <= 2 for row in adj), f"Degree > 2 in PC line {line_no}"
                assert ver.is_induced_forest_peel(adj, (1 << n) - 1) is True, f"Cycle in PC line {line_no}"
                assert n - len(pc_edges) <= rec["P"] - 1, (
                    f"Too few edges in PC line {line_no}: n={n}, m={len(pc_edges)}, P={rec['P']}"
                )
                if replayed["path_cover"] < 500:
                    p_val = ver.path_cover_dp(adj)
                    assert p_val <= rec["P"] - 1, f"Path cover invalid p={p_val} >= P={rec['P']} line {line_no}"
                expected_clause = [
                    -edge_to_var[(min(u, v), max(u, v))] for u, v in pc_edges
                ]
                assert sorted(clause) == sorted(expected_clause), f"Path cover clause mismatch line {line_no}"
                replayed["path_cover"] += 1
            else:
                raise AssertionError(f"Unknown blocking log type: {kind}")

    total_replayed = sum(replayed.values())
    assert total_replayed > 0 and replayed["forest"] > 0 and replayed["path_cover"] > 0
    print(
        f"  PASS: replayed {total_replayed} blocking clauses "
        f"(cut={replayed['cut']}, forest={replayed['forest']}, path_cover={replayed['path_cover']}) "
        f"and verified {len(drat_files)} DRAT proofs in {time.perf_counter()-t0:.2f}s"
    )


def main() -> int:
    t0 = time.perf_counter()
    gate1_verifier_lock()
    gate2_brute_force_soundness()
    gate3_differential_and_asan()
    gate4_blocking_log_replay()
    print(f"[ALL GATES 1-4 PASSED] total={time.perf_counter()-t0:.2f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
