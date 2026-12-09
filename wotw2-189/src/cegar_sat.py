#!/usr/bin/env python3
"""Exact SAT/CEGAR & Cut-Constrained SAT solver for Conjecture 189 (Written on the Wall II).

Supports:
  - Full CEGAR loop with CaDiCaL 1.9.5 (python-sat) + C++23 bitset oracle (liboracle189.dylib)
  - Cut-Constrained SAT mode (--cut-size C) with zero Hamiltonian-path CEGAR
  - Slack Ladder mode (--slack S or --slack-ladder)
  - Optional --no-ej mode for exhaustive brute-force verification on n=5..7
  - Parallel multiprocessing across (n, D) or (n, C, D) tasks (--workers)
  - DRAT proof emission (--drat) and self-contained blocking-log audit (--verify-log)
"""

from __future__ import annotations

import argparse
import concurrent.futures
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
from typing import Dict, List, Optional, Sequence, Set, Tuple

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LIB_PATH = REPO_ROOT / "build" / "liboracle189.dylib"
VERIFIER_PATH = REPO_ROOT / "verifier" / "verify_189.py"


class OracleBridge:
    """ctypes wrapper around build/liboracle189.dylib."""

    def __init__(self, lib_path: Path = DEFAULT_LIB_PATH) -> None:
        if not lib_path.exists():
            raise FileNotFoundError(
                f"Oracle library not found at {lib_path}. Run 'make' first."
            )
        self.lib = ctypes.CDLL(str(lib_path))
        u64_ptr = ctypes.POINTER(ctypes.c_uint64)
        int_ptr = ctypes.POINTER(ctypes.c_int)

        self.lib.check_2connected_cut.argtypes = [u64_ptr, ctypes.c_int, int_ptr, u64_ptr]
        self.lib.check_2connected_cut.restype = ctypes.c_int

        self.lib.find_diverse_ham_paths.argtypes = [
            u64_ptr,
            ctypes.c_int,
            ctypes.c_int,
            int_ptr,
        ]
        self.lib.find_diverse_ham_paths.restype = ctypes.c_int

        self.lib.eval_even_excess.argtypes = [
            u64_ptr,
            ctypes.c_int,
            int_ptr,
            int_ptr,
            int_ptr,
            int_ptr,
            int_ptr,
        ]
        self.lib.eval_even_excess.restype = None

    def check_2connected_cut(self, adj_masks: Sequence[int], n: int) -> Tuple[bool, int, int]:
        arr = (ctypes.c_uint64 * n)(*adj_masks)
        art = ctypes.c_int(-1)
        comp_a = ctypes.c_uint64(0)
        ok = self.lib.check_2connected_cut(arr, n, ctypes.byref(art), ctypes.byref(comp_a))
        return bool(ok == 1), int(art.value), int(comp_a.value)

    def find_diverse_ham_paths(
        self, adj_masks: Sequence[int], n: int, max_paths: int = 16
    ) -> List[List[int]]:
        arr = (ctypes.c_uint64 * n)(*adj_masks)
        buf = (ctypes.c_int * (max_paths * n))()
        cnt = self.lib.find_diverse_ham_paths(arr, n, max_paths, buf)
        paths: List[List[int]] = []
        for idx in range(cnt):
            base = idx * n
            paths.append([int(buf[base + k]) for k in range(n)])
        return paths

    def eval_even_excess(self, adj_masks: Sequence[int], n: int) -> Dict[str, int]:
        arr = (ctypes.c_uint64 * n)(*adj_masks)
        d1 = ctypes.c_int()
        d2 = ctypes.c_int()
        max_even = ctypes.c_int()
        sum_excess = ctypes.c_int()
        diam = ctypes.c_int()
        self.lib.eval_even_excess(
            arr,
            n,
            ctypes.byref(d1),
            ctypes.byref(d2),
            ctypes.byref(max_even),
            ctypes.byref(sum_excess),
            ctypes.byref(diam),
        )
        return {
            "d1": int(d1.value),
            "d2": int(d2.value),
            "max_even": int(max_even.value),
            "sum_excess": int(sum_excess.value),
            "diam": int(diam.value),
        }


def atomic_write_json(path: Path, data: object) -> None:
    """Atomically write JSON via temp file + os.replace."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=str(path.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=2)
            fh.write("\n")
        os.replace(tmp_name, path)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise


class CNFBuilder:
    """Helper managing SAT variable allocation and clause emission."""

    def __init__(self) -> None:
        self.next_var = 1
        self.clauses: List[List[int]] = []

    def new_var(self) -> int:
        v = self.next_var
        self.next_var += 1
        return v

    def add_clause(self, lits: Sequence[int]) -> None:
        self.clauses.append(list(lits))

    def add_clauses(self, cls_list: Sequence[Sequence[int]]) -> None:
        for c in cls_list:
            self.clauses.append(list(c))

    def add_and(self, out: int, a: int, b: int) -> None:
        self.clauses.append([-out, a])
        self.clauses.append([-out, b])
        self.clauses.append([-a, -b, out])

    def add_atmost(self, lits: Sequence[int], bound: int) -> None:
        if bound < 0:
            self.clauses.append([])
            return
        if bound >= len(lits):
            return
        if bound == 0:
            for x in lits:
                self.clauses.append([-x])
            return
        enc = CardEnc.atmost(
            lits=list(lits),
            bound=bound,
            top_id=self.next_var - 1,
            encoding=EncType.seqcounter,
        )
        self.next_var = max(self.next_var, enc.nv + 1)
        self.clauses.extend(enc.clauses)

    def add_atleast(self, lits: Sequence[int], bound: int) -> None:
        if bound <= 0:
            return
        if bound > len(lits):
            self.clauses.append([])
            return
        if bound == 1:
            self.clauses.append(list(lits))
            return
        if bound == len(lits):
            for x in lits:
                self.clauses.append([x])
            return
        enc = CardEnc.atleast(
            lits=list(lits),
            bound=bound,
            top_id=self.next_var - 1,
            encoding=EncType.seqcounter,
        )
        self.next_var = max(self.next_var, enc.nv + 1)
        self.clauses.extend(enc.clauses)

    def build_exact_thermometer(self, inputs: Sequence[int], max_k: Optional[int] = None) -> List[int]:
        """Build exact sequential counter where out[k-1] <=> (sum(inputs) >= k)."""
        m = len(inputs)
        if m == 0:
            return []
        cap = m if max_k is None else min(m, max_k)
        prev: List[int] = []
        for i, x in enumerate(inputs):
            row_len = min(i + 1, cap)
            curr: List[int] = []
            for k in range(1, row_len + 1):
                if i == 0 and k == 1:
                    curr.append(x)
                    continue
                v = self.new_var()
                curr.append(v)
                if k == 1:
                    self.clauses.append([-prev[0], v])
                    self.clauses.append([-x, v])
                    self.clauses.append([-v, prev[0], x])
                elif k <= len(prev):
                    # v <=> prev[k-1] | (prev[k-2] & x), using prev[k-1] => prev[k-2]
                    self.clauses.append([-prev[k - 1], v])
                    self.clauses.append([-prev[k - 2], -x, v])
                    self.clauses.append([-v, prev[k - 2]])
                    self.clauses.append([-v, prev[k - 1], x])
                else:
                    # k == i + 1 == len(prev) + 1: v <=> prev[k-2] & x
                    self.clauses.append([-prev[k - 2], -x, v])
                    self.clauses.append([-v, prev[k - 2]])
                    self.clauses.append([-v, x])
            prev = curr
        # Explicit monotonicity links for stronger unit propagation
        for k in range(1, len(prev)):
            self.clauses.append([-prev[k], prev[k - 1]])
        return prev


class GraphSATInstance:
    """SAT formula for Conjecture 189 (standard CEGAR or Cut-Constrained SAT)."""

    def __init__(
        self,
        n: int,
        D: int,
        slack: int = 0,
        no_ej: bool = False,
        min_diam: Optional[int] = None,
        min_kappa: int = 2,
        cut_size: Optional[int] = None,
        use_lex_leader: bool = False,
        use_chvatal: bool = False,
        use_bc_ce: bool = False,
        sb_mode: str = "degree",
        d1: Optional[int] = None,
    ) -> None:
        self.n = n
        self.D = D
        self.slack = slack
        self.no_ej = no_ej
        self.min_kappa = min_kappa
        self.min_diam = (2 if no_ej else 3) if min_diam is None else min_diam
        self.cut_size = cut_size
        self.use_lex_leader = use_lex_leader
        self.use_chvatal = use_chvatal
        self.use_bc_ce = use_bc_ce
        self.sb_mode = sb_mode
        self.d1 = d1
        self.drop_eq = use_chvatal or use_bc_ce or (sb_mode == "star")
        self.cnf = CNFBuilder()
        self.edge_vars: Dict[Tuple[int, int], int] = {}
        self.trivially_unsat = False
        self.unsat_reason: Optional[str] = None
        self._build()

    def e(self, u: int, v: int) -> int:
        return self.edge_vars[(u, v) if u < v else (v, u)]

    def _build(self) -> None:
        n = self.n
        D = self.D
        slack = self.slack
        min_deg = 2 if self.min_kappa >= 2 else 1

        # Parameter feasibility checks
        if n < 3:
            self.trivially_unsat = True
            self.unsat_reason = "n < 3"
            return
        if D < min_deg or D >= n:
            self.trivially_unsat = True
            self.unsat_reason = f"D={D} outside [{min_deg}, {n - 1}]"
            return
        if not self.no_ej:
            if slack == 0 and D > (n - 4) // 2:
                self.trivially_unsat = True
                self.unsat_reason = f"D={D} violates Easwar-Johari n >= 2*D + 4 (for s=0)"
                return
            if self.min_diam >= 3 and self.min_kappa >= 2 and D > n - 4:
                self.trivially_unsat = True
                self.unsat_reason = f"D={D} violates diam>=3 & d1>=2 bound D <= n - 4"
                return
        if self.cut_size is not None:
            C = self.cut_size
            if C < 2 or C > (n - 2) // 2:
                self.trivially_unsat = True
                self.unsat_reason = f"cut_size={C} outside [2, {(n - 2) // 2}]"
                return

        # Exact BFS depth cap T_max:
        # From (H_s), diam <= 2*(D+s) + 1. From Menger (kappa >= 2), diam <= floor(n/2).
        diam_menger_cap = (n // 2) if self.min_kappa >= 2 else (n - 1)
        t_max = min(diam_menger_cap, 2 * (D + slack) + 1)
        if t_max < self.min_diam:
            self.trivially_unsat = True
            self.unsat_reason = f"T_max={t_max} < min_diam={self.min_diam}"
            return

        if self.sb_mode == "star" and self.cut_size is None:
            if self.d1 is None or self.d1 < min_deg or self.d1 > D:
                self.trivially_unsat = True
                self.unsat_reason = f"d1={self.d1} outside [{min_deg}, {D}]"
                return
            if self.min_diam >= 3 and self.d1 >= n - 1:
                self.trivially_unsat = True
                self.unsat_reason = "universal vertex d1=n-1 implies diam <= 2"
                return
        # Layer upper bound on maximum degree: n <= 1 + d1 + Delta * (D + slack)
        eff_d1 = self.d1 if (self.sb_mode == "star" and self.d1 is not None) else D
        delta_lb = math.ceil((n - 1 - eff_d1) / (D + slack)) if (n - 1 - eff_d1) > 0 else 0
        if delta_lb >= n:
            self.trivially_unsat = True
            self.unsat_reason = f"Delta lower bound {delta_lb} >= n"
            return

        # 1. Edge variables
        for u in range(n):
            for v in range(u + 1, n):
                self.edge_vars[(u, v)] = self.cnf.new_var()

        # 2. Degree thermometers & symmetry breaking
        if self.cut_size is None and self.sb_mode == "star":
            d1 = int(self.d1)
            for v in range(1, d1 + 1):
                self.cnf.add_clause([self.e(0, v)])
            for v in range(d1 + 1, n):
                self.cnf.add_clause([-self.e(0, v)])

            deg_ge: List[Optional[List[int]]] = [None]
            for v in range(1, n):
                inc = [self.e(v, u) for u in range(n) if u != v]
                dg = self.cnf.build_exact_thermometer(inc)
                deg_ge.append(dg)
                self.cnf.add_clause([dg[D - 1]])  # deg(v) >= D for all v >= 1

            if D < n - 1:
                if d1 + 1 < n:
                    self.cnf.add_clause([-deg_ge[1][D], -deg_ge[d1 + 1][D]])
                else:
                    self.cnf.add_clause([-deg_ge[1][D]])

            if delta_lb > D:
                if d1 + 1 < n:
                    self.cnf.add_clause([deg_ge[d1][delta_lb - 1], deg_ge[n - 1][delta_lb - 1]])
                else:
                    self.cnf.add_clause([deg_ge[d1][delta_lb - 1]])

            for rng in (range(1, d1), range(d1 + 1, n - 1)):
                for v in rng:
                    for k in range(n - 1):
                        self.cnf.add_clause([-deg_ge[v][k], deg_ge[v + 1][k]])
                    if self.use_lex_leader:
                        self._encode_lex_pair(deg_ge, v)

            if self.use_chvatal:
                self._encode_chvatal_star(deg_ge, D)

            if self.use_bc_ce and self.min_kappa >= 2:
                self._encode_bondy_chvatal_ce_star(deg_ge, d1, D)
        elif self.cut_size is None:
            deg_ge_full: List[List[int]] = []
            for v in range(n):
                inc = [self.e(v, u) for u in range(n) if u != v]
                deg_ge_full.append(self.cnf.build_exact_thermometer(inc))
            # Sound full degree-sorting symmetry breaking: deg(0) <= deg(1) <= ... <= deg(n-1)
            for v in range(n - 1):
                for k in range(n - 1):
                    self.cnf.add_clause([-deg_ge_full[v][k], deg_ge_full[v + 1][k]])
            # Pin d_1 >= min_deg, d_1 <= D, d_2 = D
            self.cnf.add_clause([deg_ge_full[0][min_deg - 1]])
            if D < n - 1:
                self.cnf.add_clause([-deg_ge_full[0][D]])
                self.cnf.add_clause([-deg_ge_full[1][D]])
            self.cnf.add_clause([deg_ge_full[1][D - 1]])
            self.cnf.add_clause([deg_ge_full[2][D - 1]])
            if delta_lb > D:
                self.cnf.add_clause([deg_ge_full[n - 1][delta_lb - 1]])

            if self.use_lex_leader:
                for v in range(n - 1):
                    self._encode_lex_pair(deg_ge_full, v)

            if self.use_chvatal:
                self._encode_chvatal_nontraceable(deg_ge_full)

            if self.use_bc_ce and self.min_kappa >= 2:
                self._encode_bondy_chvatal_ce(deg_ge_full)
        else:
            # Cut-constrained mode: S = {0..C-1}, V \ S = {C..n-1}
            deg_ge_cut: List[List[int]] = []
            for v in range(n):
                inc = [self.e(v, u) for u in range(n) if u != v]
                deg_ge_cut.append(self.cnf.build_exact_thermometer(inc))
            C = self.cut_size
            R = C + 2
            for v in range(n):
                self.cnf.add_clause([deg_ge_cut[v][min_deg - 1]])
            for v in range(C - 1):
                for k in range(n - 1):
                    self.cnf.add_clause([-deg_ge_cut[v][k], deg_ge_cut[v + 1][k]])
            if D < n - 1:
                self.cnf.add_atleast([-deg_ge_cut[v][D] for v in range(n)], 2)
            if D > min_deg:
                self.cnf.add_atmost([-deg_ge_cut[v][D - 1] for v in range(n)], 1)
            if delta_lb > D:
                self.cnf.add_clause([deg_ge_cut[v][delta_lb - 1] for v in range(n)])

            self._encode_cut_partition(C, R, min_kappa=self.min_kappa)

        # 4. Symmetric shortest-path reachability reach[u][v][t] (1 <= t <= t_max)
        # Indexed as reach[(u, v)][t], u < v
        reach: Dict[Tuple[int, int], Dict[int, int]] = {}
        for u in range(n):
            for v in range(u + 1, n):
                reach[(u, v)] = {1: self.e(u, v)}

        def get_reach(a: int, b: int, t: int) -> int:
            return reach[(a, b) if a < b else (b, a)][t]

        for t in range(2, t_max + 1):
            for u in range(n):
                for v in range(u + 1, n):
                    r_uv_t = self.cnf.new_var()
                    reach[(u, v)][t] = r_uv_t
                    r_prev = reach[(u, v)][t - 1]
                    self.cnf.add_clause([-r_prev, r_uv_t])

                    via_vars: List[int] = []
                    for w in range(n):
                        if w == u or w == v:
                            continue
                        r_uw = get_reach(u, w, t - 1)
                        e_wv = self.e(w, v)
                        self.cnf.add_clause([-r_uw, -e_wv, r_uv_t])
                        via = self.cnf.new_var()
                        self.cnf.add_and(via, r_uw, e_wv)
                        via_vars.append(via)

                    self.cnf.add_clause([-r_uv_t, r_prev] + via_vars)

            if t == t_max:
                for u in range(n):
                    for v in range(u + 1, n):
                        self.cnf.add_clause([reach[(u, v)][t_max]])

        # 5. Diameter >= min_diam
        if self.min_diam >= 3:
            self.cnf.add_clause([-reach[(u, v)][2] for u in range(n) for v in range(u + 1, n)])
        elif self.min_diam == 2:
            self.cnf.add_clause([-self.e(u, v) for u in range(n) for v in range(u + 1, n)])

        # Direct layer-2 cap from vertex 0 in star mode
        if self.cut_size is None and self.sb_mode == "star" and self.d1 is not None:
            d1_val = int(self.d1)
            if d1_val + 1 < n:
                self.cnf.add_atmost(
                    [reach[(0, v)][2] for v in range(d1_val + 1, n)], D + slack
                )

        # 6. Even-distance indicators & (H_s) cardinality bounds
        even_ts = list(range(2, t_max + 1, 2))
        is_even: Dict[Tuple[int, int], int] = {}
        if even_ts:
            for u in range(n):
                for v in range(u + 1, n):
                    if self.drop_eq:
                        ev = self.cnf.new_var()
                        for t in even_ts:
                            self.cnf.add_clause([-reach[(u, v)][t], reach[(u, v)][t - 1], ev])
                        is_even[(u, v)] = ev
                    else:
                        eq_vars: List[int] = []
                        for t in even_ts:
                            eq = self.cnf.new_var()
                            r_t = reach[(u, v)][t]
                            r_prev = reach[(u, v)][t - 1]
                            self.cnf.add_clause([-eq, r_t])
                            self.cnf.add_clause([-eq, -r_prev])
                            self.cnf.add_clause([-r_t, r_prev, eq])
                            eq_vars.append(eq)
                        if len(eq_vars) == 1:
                            is_even[(u, v)] = eq_vars[0]
                        else:
                            ev = self.cnf.new_var()
                            for eq in eq_vars:
                                self.cnf.add_clause([-eq, ev])
                            self.cnf.add_clause([-ev] + eq_vars)
                            is_even[(u, v)] = ev

            bound = D + slack
            for u in range(n):
                lits_u = [is_even[(u, v) if u < v else (v, u)] for v in range(n) if v != u]
                self.cnf.add_atmost(lits_u, bound)

    def _encode_lex_pair(self, deg_ge: Sequence[Optional[Sequence[int]]], v: int) -> None:
        """Sound symmetry breaking: deg(v)==deg(v+1) => X(v) <=_lex X(v+1)."""
        n = self.n
        dg_v = deg_ge[v]
        dg_nxt = deg_ge[v + 1]
        assert dg_v is not None and dg_nxt is not None
        eq_deg = self.cnf.new_var()
        diffs: List[int] = []
        for k in range(n - 1):
            d = self.cnf.new_var()
            self.cnf.add_clause([-d, dg_nxt[k]])
            self.cnf.add_clause([-d, -dg_v[k]])
            diffs.append(d)
        self.cnf.add_clause([eq_deg] + diffs)

        cols = [w for w in range(n) if w != v and w != v + 1]
        prefix = eq_deg
        for idx, w in enumerate(cols):
            a = self.e(v, w)
            b = self.e(v + 1, w)
            self.cnf.add_clause([-prefix, -a, b])
            if idx + 1 < len(cols):
                nxt_prefix = self.cnf.new_var()
                self.cnf.add_clause([-prefix, a, b, nxt_prefix])
                self.cnf.add_clause([-prefix, -a, -b, nxt_prefix])
                prefix = nxt_prefix

    def _encode_chvatal_star(self, deg_ge: Sequence[Optional[Sequence[int]]], D: int) -> None:
        """Exact Chvatal (1972) path condition for star mode (deg(0)=d1<=D, deg(v>=1)>=D)."""
        n = self.n
        chv_lits: List[int] = []
        for k in range(D + 1, n // 2 + 1):
            if k - 1 <= n - 1 and n - k <= n - 1:
                ck = self.cnf.new_var()
                e1 = CardEnc.atleast(
                    lits=[-deg_ge[v][k - 1] for v in range(1, n)],
                    bound=k - 1,
                    top_id=self.cnf.next_var - 1,
                    encoding=EncType.seqcounter,
                )
                self.cnf.next_var = max(self.cnf.next_var, e1.nv + 1)
                for cl in e1.clauses:
                    self.cnf.add_clause([-ck] + cl)
                e2 = CardEnc.atleast(
                    lits=[-deg_ge[v][n - k - 1] for v in range(1, n)],
                    bound=n - k,
                    top_id=self.cnf.next_var - 1,
                    encoding=EncType.seqcounter,
                )
                self.cnf.next_var = max(self.cnf.next_var, e2.nv + 1)
                for cl in e2.clauses:
                    self.cnf.add_clause([-ck] + cl)
                chv_lits.append(ck)
        if chv_lits:
            self.cnf.add_clause(chv_lits)
        else:
            self.trivially_unsat = True
            self.unsat_reason = f"Chvatal condition proves all graphs with D={D}, n={n} traceable"

    def _encode_bondy_chvatal_ce_star(
        self, deg_ge: Sequence[Optional[Sequence[int]]], d1: int, D: int
    ) -> None:
        """Exact Bondy-Chvatal + Chvatal-Erdos for star mode (without global sort assumptions)."""
        n = self.n
        indep = [self.cnf.new_var() for _ in range(n)]
        self.cnf.add_atleast(indep, 4)
        if n < 6:
            for u in range(n):
                for v in range(u + 1, n):
                    self.cnf.add_clause([-indep[u], -indep[v], -self.e(u, v)])
            return

        if 0 <= n - 4 < n - 1:
            for v in range(1, n):
                self.cnf.add_clause([-indep[v], -deg_ge[v][n - 4]])
            if d1 >= n - 3:
                self.cnf.add_clause([-indep[0]])

        other_0 = (n - 1) - d1
        if other_0 <= 0:
            self.cnf.add_clause([-indep[0]])
        elif other_0 <= n - 1:
            for v in range(1, n):
                self.cnf.add_clause([-indep[0], -indep[v], -deg_ge[v][other_0 - 1]])

        half_k = n // 2
        for u in range(n):
            for v in range(u + 1, n):
                self.cnf.add_clause([-indep[u], -indep[v], -self.e(u, v)])
                if u >= 1:
                    if half_k - 1 < n - 1:
                        self.cnf.add_clause(
                            [-indep[u], -indep[v], -deg_ge[u][half_k - 1], -deg_ge[v][half_k - 1]]
                        )
                    for k in range(D, half_k):
                        other = (n - 1) - k
                        if 1 <= other <= n - 1:
                            self.cnf.add_clause(
                                [-indep[u], -indep[v], -deg_ge[u][k - 1], -deg_ge[v][other - 1]]
                            )
                            self.cnf.add_clause(
                                [-indep[u], -indep[v], -deg_ge[v][k - 1], -deg_ge[u][other - 1]]
                            )

    def _encode_chvatal_nontraceable(self, deg_ge: Sequence[Sequence[int]]) -> None:
        """Exact Chvatal (1972) path condition: non-traceable => exists k in 1..n//2:
        deg[k-1] <= k-1 AND deg[n-k] <= n-1-k."""
        n = self.n
        cond_lits: List[int] = []
        for k in range(1, n // 2 + 1):
            # deg[k-1] <= k-1 <=> ~deg_ge[k-1][k-1]
            # deg[n-k] <= n-1-k <=> ~deg_ge[n-k][n-k-1]
            lit_lo = -deg_ge[k - 1][k - 1]
            lit_hi = -deg_ge[n - k][n - k - 1]
            ck = self.cnf.new_var()
            self.cnf.add_and(ck, lit_lo, lit_hi)
            cond_lits.append(ck)
        if cond_lits:
            self.cnf.add_clause(cond_lits)

    def _encode_bondy_chvatal_ce(self, deg_ge: Sequence[Sequence[int]]) -> None:
        """Exact Bondy-Chvatal (n-1)-closure + Chvatal-Erdos condition (for kappa >= 2):
        If G is 2-connected and non-traceable, cl_{n-1}(G) contains an independent set I
        of size >= 4 where every pair u != v in I satisfies deg(u) + deg(v) <= n - 2."""
        n = self.n
        if n < 6:
            # For n <= 5 and kappa >= 2, no non-traceable graph exists (alpha >= 4 impossible)
            indep = [self.cnf.new_var() for _ in range(n)]
            self.cnf.add_atleast(indep, 4)
            for u in range(n):
                for v in range(u + 1, n):
                    self.cnf.add_clause([-indep[u], -indep[v], -self.e(u, v)])
            return

        indep = [self.cnf.new_var() for _ in range(n)]
        self.cnf.add_atleast(indep, 4)
        # No vertex in I can have degree >= n - 3 (since min_deg >= 2)
        if n - 4 >= 0 and n - 4 < n - 1:
            for v in range(n):
                self.cnf.add_clause([-indep[v], -deg_ge[v][n - 4]])

        half_k = n // 2  # if deg(u) >= half_k and deg(v) >= half_k -> sum >= n - 1
        for u in range(n):
            for v in range(u + 1, n):
                self.cnf.add_clause([-indep[u], -indep[v], -self.e(u, v)])
                if half_k - 1 < n - 1:
                    self.cnf.add_clause([-indep[u], -indep[v], -deg_ge[u][half_k - 1]])
                for k in range(2, half_k):
                    other = (n - 1) - k
                    if 1 <= other <= n - 1:
                        self.cnf.add_clause(
                            [-indep[u], -indep[v], -deg_ge[u][k - 1], -deg_ge[v][other - 1]]
                        )

    def _encode_cut_partition(self, C: int, R: int, min_kappa: int) -> None:
        """Encode partition of {C..n-1} into R=C+2 non-empty sorted components."""
        n = self.n
        # comp_ge[u][r] for u in C..n-1, r in 1..R-1: comp(u) >= r
        comp_ge: Dict[Tuple[int, int], int] = {}
        for u in range(C, n):
            for r in range(1, R):
                comp_ge[(u, r)] = self.cnf.new_var()

        # Monotonicity in r and non-decreasing comp(u)
        for u in range(C, n):
            for r in range(2, R):
                self.cnf.add_clause([-comp_ge[(u, r)], comp_ge[(u, r - 1)]])
        for u in range(C, n - 1):
            for r in range(1, R):
                self.cnf.add_clause([-comp_ge[(u, r)], comp_ge[(u + 1, r)]])
                if r >= 2:
                    # Step <= 1: every component 0..R-1 is non-empty
                    self.cnf.add_clause([-comp_ge[(u + 1, r)], comp_ge[(u, r - 1)]])

        # Boundary pins: comp(C) == 0, comp(n-1) == R - 1
        self.cnf.add_clause([-comp_ge[(C, 1)]])
        self.cnf.add_clause([comp_ge[(n - 1, R - 1)]])

        # part[u][r] <=> u in V_r
        part: Dict[Tuple[int, int], int] = {}
        for u in range(C, n):
            part[(u, 0)] = -comp_ge[(u, 1)]
            for r in range(1, R - 1):
                p = self.cnf.new_var()
                self.cnf.add_clause([-p, comp_ge[(u, r)]])
                self.cnf.add_clause([-p, -comp_ge[(u, r + 1)]])
                self.cnf.add_clause([-comp_ge[(u, r)], comp_ge[(u, r + 1)], p])
                part[(u, r)] = p
            part[(u, R - 1)] = comp_ge[(u, R - 1)]

        # Forbid all edges between distinct components
        for u in range(C, n):
            for v in range(u + 1, n):
                e_uv = self.e(u, v)
                for r in range(1, R):
                    self.cnf.add_clause([-comp_ge[(v, r)], comp_ge[(u, r)], -e_uv])

        # Component size symmetry breaking: |V_0| >= |V_1| >= ... >= |V_{R-1}| >= 1
        max_comp_size = (n - C) - (R - 1)
        if max_comp_size >= 2:
            size_ge: List[List[int]] = []
            for r in range(R):
                lits = [part[(u, r)] for u in range(C, n)]
                size_ge.append(self.cnf.build_exact_thermometer(lits, max_k=max_comp_size))
            for r in range(R - 1):
                for k in range(max_comp_size):
                    self.cnf.add_clause([-size_ge[r + 1][k], size_ge[r][k]])

        # Necessary 2-connectivity condition: every V_r has >= 2 distinct neighbors in S
        if min_kappa >= 2:
            for r in range(R):
                adj_s_vars: List[int] = []
                for s in range(C):
                    adj_rs = self.cnf.new_var()
                    adj_s_vars.append(adj_rs)
                    witnesses: List[int] = []
                    for u in range(C, n):
                        w = self.cnf.new_var()
                        self.cnf.add_and(w, part[(u, r)], self.e(u, s))
                        self.cnf.add_clause([-w, adj_rs])
                        witnesses.append(w)
                    self.cnf.add_clause([-adj_rs] + witnesses)
                self.cnf.add_atleast(adj_s_vars, 2)

    def decode_model(self, model: Sequence[int]) -> Tuple[List[int], List[Tuple[int, int]]]:
        """Extract adjacency bitmasks and sorted edge list from a SAT model."""
        pos = {lit for lit in model if lit > 0}
        adj_masks = [0] * self.n
        edges: List[Tuple[int, int]] = []
        for (u, v), var in self.edge_vars.items():
            if var in pos:
                adj_masks[u] |= 1 << v
                adj_masks[v] |= 1 << u
                edges.append((u, v))
        return adj_masks, edges


def run_verifier_subprocess(
    n: int,
    edges: Sequence[Tuple[int, int]],
    slack: int,
    allow_diam2: bool,
    cut_witness: Optional[Sequence[int]] = None,
) -> Dict[str, object]:
    """Independently verify a candidate counterexample via verifier/verify_189.py."""
    cmd = [sys.executable, str(VERIFIER_PATH), "--input", "-", "--slack", str(slack), "--json"]
    if allow_diam2:
        cmd.append("--allow-diam2-for-testing")
    payload: Dict[str, object] = {"n": n, "edges": [list(e) for e in edges]}
    if cut_witness is not None:
        payload["cut_witness"] = list(cut_witness)
    proc = subprocess.run(cmd, input=json.dumps(payload), text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Verifier rejected candidate (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}"
        )
    return json.loads(proc.stdout)


def solve_single_task(
    n: int,
    D: int,
    slack: int = 0,
    no_ej: bool = False,
    min_diam: Optional[int] = None,
    min_kappa: int = 2,
    cut_size: Optional[int] = None,
    max_paths: int = 16,
    timeout_sec: float = 0.0,
    drat_path: Optional[str] = None,
    blocking_log_path: Optional[str] = None,
    enumerate_feasible: bool = False,
    use_lex_leader: Optional[bool] = None,
    use_chvatal: Optional[bool] = None,
    use_bc_ce: Optional[bool] = None,
    sb_mode: Optional[str] = None,
    d1: Optional[int] = None,
    dump_seeds_path: Optional[str] = None,
    max_seeds: int = 0,
    results_dir: Optional[str] = None,
    lib_path: Path = DEFAULT_LIB_PATH,
) -> Dict[str, object]:
    """Run exact SAT/CEGAR (or Cut-SAT or feasible-enumeration) for one (n, D, s[, C, d1])."""
    t0 = time.monotonic()
    eff_lex = (not enumerate_feasible and cut_size is None) if use_lex_leader is None else use_lex_leader
    eff_chvatal = (not enumerate_feasible and cut_size is None) if use_chvatal is None else use_chvatal
    eff_bc_ce = (not enumerate_feasible and cut_size is None) if use_bc_ce is None else use_bc_ce
    eff_sb = (
        ("degree" if (enumerate_feasible or cut_size is not None or drat_path is not None) else "star")
        if sb_mode is None
        else sb_mode
    )

    if eff_sb == "star" and cut_size is None and d1 is None:
        min_deg = 2 if min_kappa >= 2 else 1
        d1_vals = list(range(min_deg, D + 1))
        if not d1_vals:
            return {
                "n": n,
                "D": D,
                "d1": None,
                "slack": slack,
                "no_ej": no_ej,
                "min_diam": (2 if no_ej else 3) if min_diam is None else min_diam,
                "min_kappa": min_kappa,
                "cut_size": None,
                "sb_mode": eff_sb,
                "status": "UNSAT",
                "iterations": 0,
                "cut_1_blocks": 0,
                "ham_path_blocks": 0,
                "blocking_clauses": 0,
                "cnf_vars": 0,
                "base_clauses": 0,
                "wall_sec": 0.0,
                "witness": None,
                "unsat_reason": "empty d1 range",
            }
        if blocking_log_path:
            lp = Path(blocking_log_path)
            lp.parent.mkdir(parents=True, exist_ok=True)
            lp.write_text("", encoding="utf-8")
        sub_results: List[Dict[str, object]] = []
        agg_iters = agg_cuts = agg_paths = agg_blocks = max_vars = max_cls = 0
        final_status = "UNSAT"
        witness_obj = None
        for d1_cur in reversed(d1_vals):
            rem_to = 0.0
            if timeout_sec > 0.0:
                rem_to = max(0.01, timeout_sec - (time.monotonic() - t0))
                if time.monotonic() - t0 >= timeout_sec:
                    final_status = "TIMEOUT"
                    break
            sub_log = (
                f"{blocking_log_path}.d{d1_cur}.tmp" if blocking_log_path else None
            )
            sr = solve_single_task(
                n=n,
                D=D,
                slack=slack,
                no_ej=no_ej,
                min_diam=min_diam,
                min_kappa=min_kappa,
                cut_size=None,
                max_paths=max_paths,
                timeout_sec=rem_to,
                drat_path=None,
                blocking_log_path=sub_log,
                enumerate_feasible=False,
                use_lex_leader=eff_lex,
                use_chvatal=eff_chvatal,
                use_bc_ce=eff_bc_ce,
                sb_mode="star",
                d1=d1_cur,
                dump_seeds_path=dump_seeds_path,
                max_seeds=max_seeds,
                results_dir=results_dir,
                lib_path=lib_path,
            )
            if sub_log and Path(sub_log).exists():
                with open(blocking_log_path, "a", encoding="utf-8") as afh:
                    afh.write(Path(sub_log).read_text(encoding="utf-8"))
                Path(sub_log).unlink()
            sub_results.append(sr)
            agg_iters += int(sr["iterations"])
            agg_cuts += int(sr["cut_1_blocks"])
            agg_paths += int(sr["ham_path_blocks"])
            agg_blocks += int(sr["blocking_clauses"])
            max_vars = max(max_vars, int(sr["cnf_vars"]))
            max_cls = max(max_cls, int(sr["base_clauses"]))
            if sr["status"] == "SAT":
                final_status = "SAT"
                witness_obj = sr["witness"]
                break
            if sr["status"] == "TIMEOUT":
                final_status = "TIMEOUT"
                break
        return {
            "n": n,
            "D": D,
            "d1": None,
            "slack": slack,
            "no_ej": no_ej,
            "min_diam": (2 if no_ej else 3) if min_diam is None else min_diam,
            "min_kappa": min_kappa,
            "cut_size": None,
            "sb_mode": eff_sb,
            "status": final_status,
            "iterations": agg_iters,
            "cut_1_blocks": agg_cuts,
            "ham_path_blocks": agg_paths,
            "blocking_clauses": agg_blocks,
            "cnf_vars": max_vars,
            "base_clauses": max_cls,
            "wall_sec": round(time.monotonic() - t0, 6),
            "witness": witness_obj,
            "d1_slices": sub_results,
            "feasible_count": None,
            "feasible_canonical": None,
        }

    inst = GraphSATInstance(
        n=n,
        D=D,
        slack=slack,
        no_ej=no_ej,
        min_diam=min_diam,
        min_kappa=min_kappa,
        cut_size=cut_size,
        use_lex_leader=eff_lex,
        use_chvatal=eff_chvatal,
        use_bc_ce=eff_bc_ce,
        sb_mode=eff_sb,
        d1=d1,
    )

    base_result: Dict[str, object] = {
        "n": n,
        "D": D,
        "d1": d1,
        "slack": slack,
        "no_ej": no_ej,
        "min_diam": inst.min_diam,
        "min_kappa": min_kappa,
        "cut_size": cut_size,
        "sb_mode": eff_sb,
        "status": "UNSAT",
        "iterations": 0,
        "cut_1_blocks": 0,
        "ham_path_blocks": 0,
        "blocking_clauses": 0,
        "cnf_vars": inst.cnf.next_var - 1,
        "base_clauses": len(inst.cnf.clauses),
        "wall_sec": 0.0,
        "witness": None,
        "feasible_count": 0 if enumerate_feasible else None,
        "feasible_canonical": [] if enumerate_feasible else None,
    }

    if inst.trivially_unsat:
        base_result["unsat_reason"] = inst.unsat_reason
        base_result["wall_sec"] = round(time.monotonic() - t0, 6)
        return base_result

    oracle = OracleBridge(lib_path)
    all_mask = (1 << n) - 1
    deadline = (t0 + timeout_sec) if timeout_sec > 0.0 else None

    use_proof = drat_path is not None
    solver = Cadical195(bootstrap_with=inst.cnf.clauses, with_proof=use_proof)
    all_clauses: Optional[List[List[int]]] = (
        [list(c) for c in inst.cnf.clauses] if use_proof else None
    )

    log_fh = None
    if blocking_log_path:
        lp = Path(blocking_log_path)
        lp.parent.mkdir(parents=True, exist_ok=True)
        log_fh = open(lp, "w", encoding="utf-8")

    seed_fh = None
    seeds_written = 0
    if dump_seeds_path and max_seeds > 0:
        sp = Path(dump_seeds_path)
        sp.parent.mkdir(parents=True, exist_ok=True)
        seed_fh = open(sp, "a", encoding="utf-8")

    feasible_models: List[List[Tuple[int, int]]] = []

    def add_blocking_clause(clause: List[int]) -> None:
        solver.add_clause(clause)
        if all_clauses is not None:
            all_clauses.append(list(clause))
        base_result["blocking_clauses"] = int(base_result["blocking_clauses"]) + 1

    try:
        while True:
            base_result["iterations"] = int(base_result["iterations"]) + 1
            it = int(base_result["iterations"])

            # Solve with conflict-budget polling if timeout is configured
            sat: Optional[bool]
            if deadline is None:
                sat = solver.solve()
            else:
                sat = None
                while True:
                    rem = deadline - time.monotonic()
                    if rem <= 0.0:
                        base_result["status"] = "TIMEOUT"
                        break
                    solver.conf_budget(50000)
                    sat = solver.solve_limited()
                    if sat is not None:
                        break
                if base_result["status"] == "TIMEOUT":
                    break

            if sat is False:
                base_result["status"] = "UNSAT"
                if drat_path:
                    proof_lines = solver.get_proof()
                    dp = Path(drat_path)
                    dp.parent.mkdir(parents=True, exist_ok=True)
                    with open(dp, "w", encoding="utf-8") as pfh:
                        for line in proof_lines:
                            pfh.write(line + "\n")
                    cnf_out = Path(str(drat_path) + ".cnf")
                    with open(cnf_out, "w", encoding="utf-8") as cfh:
                        cfh.write(
                            f"p cnf {inst.cnf.next_var - 1} {len(all_clauses or [])}\n"
                        )
                        for cl in all_clauses or []:
                            cfh.write(" ".join(str(x) for x in cl) + " 0\n")
                break

            model = solver.get_model()
            adj_masks, edges = inst.decode_model(model)

            # 1. Check 2-connectivity if min_kappa >= 2
            if min_kappa >= 2:
                is_2conn, art, comp_a = oracle.check_2connected_cut(adj_masks, n)
                if not is_2conn:
                    excl = (1 << art) if art >= 0 else 0
                    comp_b = (all_mask ^ excl) ^ comp_a
                    a_list = [v for v in range(n) if (comp_a >> v) & 1]
                    b_list = [v for v in range(n) if (comp_b >> v) & 1]
                    clause = [inst.e(x, y) for x in a_list for y in b_list]
                    add_blocking_clause(clause)
                    base_result["cut_1_blocks"] = int(base_result["cut_1_blocks"]) + 1
                    if log_fh is not None:
                        log_fh.write(
                            json.dumps(
                                {
                                    "iter": it,
                                    "type": "cut_1",
                                    "n": n,
                                    "D": D,
                                    "slack": slack,
                                    "a": art,
                                    "A": a_list,
                                    "B": b_list,
                                    "adj_masks": adj_masks,
                                    "clause_edges": [
                                        [min(x, y), max(x, y)] for x in a_list for y in b_list
                                    ],
                                }
                            )
                            + "\n"
                        )
                    continue

            if seed_fh is not None and seeds_written < max_seeds:
                seed_fh.write(
                    json.dumps({"n": n, "D": D, "slack": slack, "adj_masks": adj_masks}) + "\n"
                )
                seeds_written += 1

            # Enumeration mode (used for Gate 2 brute-force verification)
            if enumerate_feasible:
                feasible_models.append([list(e) for e in edges])
                base_result["feasible_count"] = len(feasible_models)
                # Block this exact labeled graph
                full_block = [
                    (-var if ((adj_masks[u] >> v) & 1) else var)
                    for (u, v), var in inst.edge_vars.items()
                ]
                add_blocking_clause(full_block)
                continue

            # 2. Check traceability (skip Posa loop in Cut-Constrained mode, go straight to verifier)
            if cut_size is None:
                paths = oracle.find_diverse_ham_paths(adj_masks, n, max_paths=max_paths)
                if paths:
                    for p in paths:
                        clause = [-inst.e(p[i], p[i + 1]) for i in range(n - 1)]
                        add_blocking_clause(clause)
                        base_result["ham_path_blocks"] = int(base_result["ham_path_blocks"]) + 1
                        if log_fh is not None:
                            log_fh.write(
                                json.dumps(
                                    {
                                        "iter": it,
                                        "type": "ham_path",
                                        "n": n,
                                        "D": D,
                                        "slack": slack,
                                        "path": p,
                                        "adj_masks": adj_masks,
                                        "clause_edges": [
                                            [min(p[i], p[i + 1]), max(p[i], p[i + 1])]
                                            for i in range(n - 1)
                                        ],
                                    }
                                )
                                + "\n"
                            )
                    continue

            # 3. Candidate NON-TRACEABLE witness! Invoke independent verifier subprocess
            cut_w = list(range(cut_size)) if cut_size is not None else None
            verified = run_verifier_subprocess(
                n=n,
                edges=edges,
                slack=slack,
                allow_diam2=(inst.min_diam < 3),
                cut_witness=cut_w,
            )
            base_result["status"] = "SAT"
            base_result["witness"] = verified
            if results_dir and slack == 0 and inst.min_diam >= 3 and min_kappa >= 2:
                ce_path = Path(results_dir) / "COUNTEREXAMPLE_FOUND.json"
                atomic_write_json(ce_path, verified)
                print(f"[CONFIRMED COUNTEREXAMPLE] n={n} D={D} saved to {ce_path}", flush=True)
            break
    finally:
        solver.delete()
        if log_fh is not None:
            log_fh.close()
        if seed_fh is not None:
            seed_fh.close()

    if enumerate_feasible:
        base_result["feasible_graphs"] = feasible_models

    base_result["wall_sec"] = round(time.monotonic() - t0, 6)
    return base_result


def verify_blocking_log(log_path: Path) -> Dict[str, object]:
    """Independently replay every entry in blocking_log.jsonl and validate every clause."""
    cuts_checked = 0
    paths_checked = 0
    total = 0

    with open(log_path, "r", encoding="utf-8") as fh:
        for line_no, raw in enumerate(fh, start=1):
            raw = raw.strip()
            if not raw:
                continue
            total += 1
            rec = json.loads(raw)
            n = int(rec["n"])
            adj_masks = rec["adj_masks"]
            if len(adj_masks) != n:
                raise AssertionError(f"Line {line_no}: adj_masks length != {n}")
            all_mask = (1 << n) - 1
            for u in range(n):
                if (adj_masks[u] >> u) & 1:
                    raise AssertionError(f"Line {line_no}: self-loop at {u}")
                for v in range(u + 1, n):
                    if ((adj_masks[u] >> v) & 1) != ((adj_masks[v] >> u) & 1):
                        raise AssertionError(f"Line {line_no}: asymmetric adjacency ({u},{v})")

            kind = rec["type"]
            if kind == "cut_1":
                a = int(rec["a"])
                A = set(rec["A"])
                B = set(rec["B"])
                if not A or not B or (A & B):
                    raise AssertionError(f"Line {line_no}: invalid A/B cut partition")
                expected_union = set(range(n)) - ({a} if a >= 0 else set())
                if (A | B) != expected_union:
                    raise AssertionError(f"Line {line_no}: A|B does not match V\\{{a}}")
                if a >= 0 and (a in A or a in B):
                    raise AssertionError(f"Line {line_no}: articulation {a} inside A or B")
                for x in A:
                    for y in B:
                        if (adj_masks[x] >> y) & 1:
                            raise AssertionError(
                                f"Line {line_no}: edge ({x},{y}) crosses claimed 1-cut!"
                            )
                expected_clause = sorted((min(x, y), max(x, y)) for x in A for y in B)
                logged_clause = sorted((min(e[0], e[1]), max(e[0], e[1])) for e in rec["clause_edges"])
                if expected_clause != logged_clause:
                    raise AssertionError(f"Line {line_no}: cut_1 clause mismatch")
                cuts_checked += 1

            elif kind == "ham_path":
                path = rec["path"]
                if len(path) != n or set(path) != set(range(n)):
                    raise AssertionError(f"Line {line_no}: invalid Hamiltonian path permutation")
                expected_edges = []
                for i in range(n - 1):
                    u, v = path[i], path[i + 1]
                    if not ((adj_masks[u] >> v) & 1):
                        raise AssertionError(
                            f"Line {line_no}: missing path edge ({u},{v}) in logged graph"
                        )
                    expected_edges.append((min(u, v), max(u, v)))
                expected_edges.sort()
                logged_edges = sorted((min(e[0], e[1]), max(e[0], e[1])) for e in rec["clause_edges"])
                if expected_edges != logged_edges:
                    raise AssertionError(f"Line {line_no}: ham_path clause mismatch")
                paths_checked += 1
            else:
                raise AssertionError(f"Line {line_no}: unknown log entry type {kind!r}")

    return {
        "log_path": str(log_path),
        "total_entries": total,
        "cuts_verified": cuts_checked,
        "paths_verified": paths_checked,
        "valid": True,
    }


def _worker_task(kwargs: Dict[str, object]) -> Dict[str, object]:
    return solve_single_task(**kwargs)


def valid_d_range(
    n: int,
    no_ej: bool,
    min_kappa: int,
    slack: int = 0,
    min_diam: Optional[int] = None,
) -> List[int]:
    lo = 2 if min_kappa >= 2 else 1
    eff_diam = (2 if no_ej else 3) if min_diam is None else min_diam
    if no_ej:
        hi = n - 1
    elif slack == 0:
        hi = (n - 4) // 2
    elif eff_diam >= 3 and min_kappa >= 2:
        hi = n - 4
    else:
        hi = n - 1
    if hi < lo:
        return []
    return list(range(lo, hi + 1))


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact SAT/CEGAR & Cut-Constrained SAT solver for Conjecture 189"
    )
    parser.add_argument("--n", type=int, help="Single vertex count n")
    parser.add_argument("--n-min", type=int, help="Minimum n for range sweep")
    parser.add_argument("--n-max", type=int, help="Maximum n for range sweep")
    parser.add_argument("--D", "--d2", dest="D", type=int, help="Target second-smallest degree d_2")
    parser.add_argument("--slack", "-s", type=int, default=0, help="Slack s >= 0 (default: 0)")
    parser.add_argument(
        "--slack-ladder",
        action="store_true",
        help="Find smallest s >= slack with a SAT hit for each n",
    )
    parser.add_argument("--max-slack", type=int, default=10, help="Max slack for --slack-ladder")
    parser.add_argument("--cut-size", type=int, help="Cut-Constrained SAT cut size C")
    parser.add_argument(
        "--cut-sweep",
        action="store_true",
        help="Sweep all valid cut sizes C in [2, floor((n-2)/2)]",
    )
    parser.add_argument("--no-ej", action="store_true", help="Disable Easwar-Johari restrictions")
    parser.add_argument("--min-diam", type=int, choices=[1, 2, 3], help="Override minimum diameter")
    parser.add_argument("--min-kappa", type=int, choices=[1, 2], default=2, help="Min connectivity")
    parser.add_argument("--max-paths", type=int, default=16, help="Max diverse paths per CEGAR iter")
    parser.add_argument(
        "--sb-mode",
        type=str,
        choices=["star", "degree"],
        default="star",
        help="Symmetry-breaking mode for full CEGAR (default: star)",
    )
    parser.add_argument("--workers", type=int, default=1, help="Concurrent worker processes")
    parser.add_argument("--timeout", type=float, default=0.0, help="Per-task timeout in seconds")
    parser.add_argument("--drat", type=str, help="Emit DRAT proof (single-task mode)")
    parser.add_argument("--blocking-log", type=str, help="Path for blocking_log.jsonl")
    parser.add_argument("--verify-log", type=str, help="Verify a blocking_log.jsonl file and exit")
    parser.add_argument("--dump-seeds", type=str, help="Append feasible 2-conn graphs to JSONL")
    parser.add_argument("--max-seeds", type=int, default=0, help="Max seeds per task to dump")
    parser.add_argument("--results-dir", type=str, default="results", help="Output summary dir")
    parser.add_argument("--out", type=str, help="Optional explicit JSON summary file path")
    args = parser.parse_args(argv)

    if args.verify_log:
        rep = verify_blocking_log(Path(args.verify_log))
        print(json.dumps(rep, indent=2))
        return 0

    if args.n is not None:
        ns = [args.n]
    elif args.n_min is not None and args.n_max is not None:
        ns = list(range(args.n_min, args.n_max + 1))
    else:
        parser.error("Specify --n or --n-min/--n-max (or --verify-log)")

    results_dir = str(REPO_ROOT / args.results_dir) if not os.path.isabs(args.results_dir) else args.results_dir

    # Slack ladder mode
    if args.slack_ladder:
        ladder_out: Dict[str, object] = {"mode": "slack_ladder", "results": []}
        for n in ns:
            found_s: Optional[int] = None
            n_entries = []
            for s in range(args.slack, args.max_slack + 1):
                ds = (
                    [args.D]
                    if args.D is not None
                    else valid_d_range(n, args.no_ej, args.min_kappa, slack=s, min_diam=args.min_diam)
                )
                if not ds:
                    continue
                # Order D descending from high D first (higher D hits SAT fastest on slack ladder)
                ordered_ds = sorted(ds, reverse=True)
                tasks = [
                    {
                        "n": n,
                        "D": d,
                        "slack": s,
                        "no_ej": args.no_ej,
                        "min_diam": args.min_diam,
                        "min_kappa": args.min_kappa,
                        "cut_size": args.cut_size,
                        "max_paths": args.max_paths,
                        "timeout_sec": args.timeout,
                        "results_dir": results_dir,
                    }
                    for d in ordered_ds
                ]
                res_list: List[Dict[str, object]] = []
                sat_hit = False
                if args.workers > 1 and len(tasks) > 1:
                    pool = mp.Pool(processes=min(args.workers, len(tasks)))
                    try:
                        for r in pool.imap_unordered(_worker_task, tasks):
                            res_list.append(r)
                            print(
                                f"[LADDER] n={r['n']} D={r['D']} s={r['slack']} -> {r['status']} "
                                f"({r['wall_sec']:.3f}s, iters={r['iterations']}, "
                                f"cuts={r['cut_1_blocks']}, paths={r['ham_path_blocks']})",
                                flush=True,
                            )
                            if r["status"] == "SAT":
                                sat_hit = True
                                pool.terminate()
                                break
                        else:
                            pool.close()
                    finally:
                        pool.join()
                else:
                    for t in tasks:
                        r = solve_single_task(**t)
                        res_list.append(r)
                        print(
                            f"[LADDER] n={r['n']} D={r['D']} s={r['slack']} -> {r['status']} "
                            f"({r['wall_sec']:.3f}s, iters={r['iterations']}, "
                            f"cuts={r['cut_1_blocks']}, paths={r['ham_path_blocks']})",
                            flush=True,
                        )
                        if r["status"] == "SAT":
                            sat_hit = True
                            break
                n_entries.extend(res_list)
                timeouts = [r for r in res_list if r["status"] == "TIMEOUT"]
                if sat_hit:
                    found_s = s
                    break
                if timeouts:
                    break
            ladder_out["results"].append({"n": n, "s_star": found_s, "runs": n_entries})
        out_path = Path(args.out) if args.out else (Path(results_dir) / "slack_ladder_summary.json")
        atomic_write_json(out_path, ladder_out)
        print(f"[SAVED] {out_path}")
        return 0

    # Standard / Cut-Constrained task list
    tasks: List[Dict[str, object]] = []
    min_deg = 2 if args.min_kappa >= 2 else 1
    for n in ns:
        ds = (
            [args.D]
            if args.D is not None
            else valid_d_range(n, args.no_ej, args.min_kappa, slack=args.slack, min_diam=args.min_diam)
        )
        if args.cut_sweep:
            cs: List[Optional[int]] = list(range(2, (n - 2) // 2 + 1))
        else:
            cs = [args.cut_size]
        for c in cs:
            for d in ds:
                eff_sb = "degree" if (c is not None or args.drat is not None) else args.sb_mode
                d1_list: List[Optional[int]] = (
                    list(range(min_deg, d + 1))
                    if (eff_sb == "star" and args.workers > 1 and args.drat is None)
                    else [None]
                )
                for d1_val in d1_list:
                    log_p = args.blocking_log
                    if log_p is None and len(ns) == 1 and len(ds) == 1 and len(cs) == 1:
                        tag = f"n{n}_D{d}_s{args.slack}"
                        if c is not None:
                            tag += f"_C{c}"
                        if d1_val is not None:
                            tag += f"_d1_{d1_val}"
                        log_p = str(Path(results_dir) / f"blocking_log_{tag}.jsonl")
                    tasks.append(
                        {
                            "n": n,
                            "D": d,
                            "slack": args.slack,
                            "no_ej": args.no_ej,
                            "min_diam": args.min_diam,
                            "min_kappa": args.min_kappa,
                            "cut_size": c,
                            "max_paths": args.max_paths,
                            "timeout_sec": args.timeout,
                            "drat_path": args.drat if len(tasks) == 0 else None,
                            "blocking_log_path": log_p,
                            "sb_mode": eff_sb,
                            "d1": d1_val,
                            "dump_seeds_path": args.dump_seeds,
                            "max_seeds": args.max_seeds,
                            "results_dir": results_dir,
                        }
                    )

    if args.drat and len(tasks) > 1:
        parser.error("--drat is only supported for a single (n, D[, C]) task")

    if args.workers > 1 and len(tasks) > 1:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
            results = list(ex.map(_worker_task, tasks))
    else:
        results = [solve_single_task(**t) for t in tasks]

    for r in results:
        c_str = f" C={r['cut_size']}" if r["cut_size"] is not None else ""
        d1_str = f" d1={r['d1']}" if r.get("d1") is not None else ""
        print(
            f"[CEGAR] n={r['n']} D={r['D']}{d1_str}{c_str} s={r['slack']} -> {r['status']} "
            f"({r['wall_sec']:.3f}s, iters={r['iterations']}, "
            f"cuts={r['cut_1_blocks']}, paths={r['ham_path_blocks']}, "
            f"vars={r['cnf_vars']}, base_cls={r['base_clauses']})",
            flush=True,
        )

    out_path = Path(args.out) if args.out else (Path(results_dir) / "cegar_summary.json")
    atomic_write_json(out_path, {"tasks": results})
    return 0


if __name__ == "__main__":
    sys.exit(main())
