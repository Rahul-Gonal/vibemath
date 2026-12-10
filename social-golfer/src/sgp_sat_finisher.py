#!/usr/bin/env python3
"""Exact CaDiCaL 1.9.5 suffix finisher for Adjacent-Size Social Golfer (35, 4^5 5^3).

Completes a collision-free k-round prefix to R target rounds (e.g. R=8 or R=9),
enforcing exact pair uniqueness and exact b_g <= 7 (for R=9) cardinality bounds.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time
from typing import Any

from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195

NUM_GOLFERS = 35
NUM_GROUPS = 8
NUM_FOUR_GROUPS = 5
TOTAL_PAIRS = NUM_GOLFERS * (NUM_GOLFERS - 1) // 2  # 595


def canonicalize_schedule(rounds: list[list[list[int]]]) -> list[list[list[int]]]:
    """Sort golfer IDs within groups and groups by (size, members) within rounds."""
    out: list[list[list[int]]] = []
    for rnd in rounds:
        sorted_groups = [sorted(grp) for grp in rnd]
        sorted_groups.sort(key=lambda grp: (len(grp), grp))
        out.append(sorted_groups)
    return out


def atomic_write_json(path: Path, data: Any) -> None:
    """Atomically write JSON to path via temporary file + os.replace."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.parent / f".tmp_{path.name}_{os.getpid()}"
    tmp_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_path, path)


def verify_with_subprocess(
    schedule: list[list[list[int]]],
    target_rounds: int,
    verifier_path: Path,
) -> tuple[bool, str]:
    """Verify completed schedule by invoking verifier/verify_sgp.py in a subprocess."""
    results_dir = Path("results")
    results_dir.mkdir(parents=True, exist_ok=True)
    tmp_path = results_dir / f".tmp_sat_verify_r{target_rounds}_{os.getpid()}.json"
    try:
        tmp_path.write_text(json.dumps(schedule, indent=2) + "\n", encoding="utf-8")
        proc = subprocess.run(
            [
                sys.executable,
                str(verifier_path),
                str(tmp_path),
                "--expected-rounds",
                str(target_rounds),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        output = (proc.stdout + "\n" + proc.stderr).strip()
        return proc.returncode == 0, output
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def analyze_prefix(
    prefix_rounds: list[list[list[int]]],
    target_rounds: int,
    max_five_cap: int | None = None,
) -> tuple[bool, str, set[tuple[int, int]], list[int], list[int]]:
    """Validate a prefix schedule and extract paired edges, b_g counts, and degrees."""
    if max_five_cap is None:
        max_five_cap = min(target_rounds, 34 - 3 * target_rounds)

    seen_pairs: set[tuple[int, int]] = set()
    five_cnt = [0] * NUM_GOLFERS
    degrees = [0] * NUM_GOLFERS

    for r_idx, rnd in enumerate(prefix_rounds):
        if len(rnd) != NUM_GROUPS:
            return False, f"Prefix round {r_idx} has {len(rnd)} groups (expected 8).", set(), [], []
        sizes = sorted(len(g) for g in rnd)
        if sizes != [4, 4, 4, 4, 4, 5, 5, 5]:
            return False, f"Prefix round {r_idx} invalid group sizes {sizes}.", set(), [], []
        flat = sorted(x for grp in rnd for x in grp)
        if flat != list(range(NUM_GOLFERS)):
            return False, f"Prefix round {r_idx} invalid golfer set.", set(), [], []

        for grp in rnd:
            sz = len(grp)
            if sz == 5:
                for g in grp:
                    five_cnt[g] += 1
            for i in range(sz):
                u = grp[i]
                degrees[u] += sz - 1
                for j in range(i + 1, sz):
                    v = grp[j]
                    pair = (u, v) if u < v else (v, u)
                    if pair in seen_pairs:
                        return False, f"Prefix collision on pair {pair} in round {r_idx}.", set(), [], []
                    seen_pairs.add(pair)

    rem = target_rounds - len(prefix_rounds)
    if rem <= 0:
        return False, f"Prefix already has {len(prefix_rounds)} >= {target_rounds} rounds.", set(), [], []

    for g in range(NUM_GOLFERS):
        if five_cnt[g] > max_five_cap:
            return False, f"Golfer {g} exceeds five-group cap {max_five_cap}.", set(), [], []
        if 34 - degrees[g] < 3 * rem:
            return False, f"Golfer {g} lacks remaining degree slack.", set(), [], []

    total_five_slack = sum(min(rem, max_five_cap - five_cnt[g]) for g in range(NUM_GOLFERS))
    if total_five_slack < 15 * rem:
        return False, "Insufficient total five-group capacity across remaining rounds.", set(), [], []

    return True, "ok", seen_pairs, five_cnt, degrees


def solve_prefix_sat(
    prefix_rounds: list[list[list[int]]],
    target_rounds: int = 9,
    timeout_sec: float = 30.0,
    max_five_cap: int | None = None,
) -> tuple[str, list[list[list[int]]] | None, dict[str, Any]]:
    """Run CaDiCaL 1.9.5 to extend prefix_rounds to target_rounds.

    Returns (status, completed_schedule_or_None, stats) where status is
    'SAT', 'UNSAT', or 'TIMEOUT'.
    """
    t0 = time.monotonic()
    k = len(prefix_rounds)
    rem = target_rounds - k
    if max_five_cap is None:
        max_five_cap = min(target_rounds, 34 - 3 * target_rounds)

    if rem == 0:
        ok, _, _, _, _ = analyze_prefix(prefix_rounds[:-1], target_rounds, max_five_cap)
        if ok:
            return "SAT", canonicalize_schedule(prefix_rounds), {"k": k, "elapsed": 0.0}

    ok, reason, seen_pairs, five_cnt_prefix, _ = analyze_prefix(
        prefix_rounds, target_rounds, max_five_cap
    )
    if not ok:
        return "UNSAT", None, {"k": k, "reason": reason, "elapsed": time.monotonic() - t0}

    vpool = IDPool()

    # Core variables: in_grp[r][g][m]
    in_grp: list[list[list[int]]] = [
        [
            [vpool.id(f"in_{r}_{g}_{m}") for m in range(NUM_GROUPS)]
            for g in range(NUM_GOLFERS)
        ]
        for r in range(rem)
    ]

    clauses: list[list[int]] = []

    # 1. Exact assignment & group-size cardinalities per remaining round
    for r in range(rem):
        for g in range(NUM_GOLFERS):
            enc = CardEnc.equals(
                lits=in_grp[r][g],
                bound=1,
                vpool=vpool,
                encoding=EncType.pairwise,
            )
            clauses.extend(enc.clauses)

        for m in range(NUM_GROUPS):
            cap = 4 if m < NUM_FOUR_GROUPS else 5
            enc = CardEnc.equals(
                lits=[in_grp[r][g][m] for g in range(NUM_GOLFERS)],
                bound=cap,
                vpool=vpool,
                encoding=EncType.seqcounter,
            )
            clauses.extend(enc.clauses)

    # 2. Pair uniqueness + auxiliary pair variables together[r][u][v]
    for u in range(NUM_GOLFERS):
        for v in range(u + 1, NUM_GOLFERS):
            if (u, v) in seen_pairs:
                for r in range(rem):
                    for m in range(NUM_GROUPS):
                        clauses.append([-in_grp[r][u][m], -in_grp[r][v][m]])
            else:
                if rem == 1:
                    continue
                tog_vars = [vpool.id(f"tog_{r}_{u}_{v}") for r in range(rem)]
                for r in range(rem):
                    tv = tog_vars[r]
                    for m in range(NUM_GROUPS):
                        clauses.append([-in_grp[r][u][m], -in_grp[r][v][m], tv])
                enc = CardEnc.atmost(
                    lits=tog_vars,
                    bound=1,
                    vpool=vpool,
                    encoding=EncType.pairwise,
                )
                clauses.extend(enc.clauses)

    # 3. Exact b_g <= max_five_cap cap
    for g in range(NUM_GOLFERS):
        rem_cap = max_five_cap - five_cnt_prefix[g]
        if rem_cap == 0:
            for r in range(rem):
                for m in range(NUM_FOUR_GROUPS, NUM_GROUPS):
                    clauses.append([-in_grp[r][g][m]])
        elif rem_cap < rem:
            five_lits = [
                in_grp[r][g][m]
                for r in range(rem)
                for m in range(NUM_FOUR_GROUPS, NUM_GROUPS)
            ]
            enc = CardEnc.atmost(
                lits=five_lits,
                bound=rem_cap,
                vpool=vpool,
                encoding=EncType.seqcounter,
            )
            clauses.extend(enc.clauses)

    # 4. Symmetry breaking within each remaining round and across remaining rounds
    for r in range(rem):
        # Golfer 0 must sit in group 0 (min of 4-groups) or group 5 (min of 5-groups)
        clauses.append([in_grp[r][0][0], in_grp[r][0][5]])
        for m in (1, 2, 3, 4, 6, 7):
            clauses.append([-in_grp[r][0][m]])

        # Order minimum golfer ID increasingly across groups 0..4 and groups 5..7
        for m in (0, 1, 2, 3, 5, 6):
            prefix_has: list[int] = [in_grp[r][0][m]]
            for g in range(1, NUM_GOLFERS):
                prev_p = prefix_has[g - 1]
                cur = in_grp[r][g][m]
                p = vpool.id(f"ph_{r}_{m}_{g}")
                clauses.append([-prev_p, p])
                clauses.append([-cur, p])
                clauses.append([-p, prev_p, cur])
                prefix_has.append(p)
                clauses.append([-in_grp[r][g][m + 1], prev_p])

    for r in range(rem - 1):
        # Golfer 0's 4-group remaining rounds precede 5-group remaining rounds
        clauses.append([-in_grp[r][0][5], in_grp[r + 1][0][5]])

    solver = Cadical195(bootstrap_with=clauses)
    res: bool | None = None
    timed_out = False

    try:
        if timeout_sec > 0:
            deadline = time.monotonic() + timeout_sec
            while True:
                if time.monotonic() >= deadline:
                    timed_out = True
                    break
                solver.conf_budget(2500)
                res = solver.solve_limited()
                if res is not None:
                    break
        else:
            res = solver.solve()
        model = solver.get_model() if res is True else None
    finally:
        solver.delete()

    elapsed = time.monotonic() - t0
    stats = {
        "k": k,
        "rem": rem,
        "vars": vpool.top,
        "clauses": len(clauses),
        "elapsed": elapsed,
    }

    if res is True and model is not None:
        pos = {lit for lit in model if lit > 0}
        suffix_rounds: list[list[list[int]]] = []
        for r in range(rem):
            groups: list[list[int]] = [[] for _ in range(NUM_GROUPS)]
            for g in range(NUM_GOLFERS):
                for m in range(NUM_GROUPS):
                    if in_grp[r][g][m] in pos:
                        groups[m].append(g)
                        break
            suffix_rounds.append(groups)
        full = canonicalize_schedule(prefix_rounds + suffix_rounds)
        return "SAT", full, stats

    if res is False and not timed_out:
        return "UNSAT", None, stats
    return "TIMEOUT", None, stats


def _worker_solve_task(
    task: tuple[int, list[list[list[int]]], int, float, int | None],
) -> tuple[int, str, list[list[list[int]]] | None, dict[str, Any]]:
    idx, prefix_rounds, target_rounds, timeout_sec, max_five_cap = task
    status, sched, stats = solve_prefix_sat(
        prefix_rounds,
        target_rounds=target_rounds,
        timeout_sec=timeout_sec,
        max_five_cap=max_five_cap,
    )
    return idx, status, sched, stats


def load_prefixes_jsonl(path: Path) -> list[dict[str, Any]]:
    """Load deduplicated prefix entries from JSONL, prioritized by highest k then lowest max_five."""
    records: list[dict[str, Any]] = []
    seen_hashes: set[str] = set()
    with path.open("r", encoding="utf-8") as fh:
        for line_no, raw in enumerate(fh, start=1):
            line = raw.strip()
            if not line:
                continue
            obj = json.loads(line)
            if isinstance(obj, list):
                rounds = obj
                key = json.dumps(canonicalize_schedule(rounds))
                rec = {
                    "rounds": rounds,
                    "k": len(rounds),
                    "max_five_groups": 7,
                    "slack_sum": 0,
                    "hash": key,
                    "line": line_no,
                }
            elif isinstance(obj, dict) and "rounds" in obj:
                rounds = obj["rounds"]
                key = str(obj.get("hash") or json.dumps(canonicalize_schedule(rounds)))
                rec = {
                    "rounds": rounds,
                    "k": int(obj.get("k", len(rounds))),
                    "max_five_groups": int(obj.get("max_five_groups", 7)),
                    "slack_sum": int(obj.get("slack_sum", 0)),
                    "hash": key,
                    "line": line_no,
                }
            else:
                continue
            if rec["hash"] in seen_hashes:
                continue
            seen_hashes.add(rec["hash"])
            records.append(rec)

    records.sort(
        key=lambda r: (-r["k"], r["max_five_groups"], -r["slack_sum"], r["line"])
    )
    return records


def handle_sat_success(
    schedule: list[list[list[int]]],
    target_rounds: int,
    out_path: Path | None,
    verifier_path: Path,
) -> bool:
    """Verify SAT hit via subprocess verifier and atomically write outputs."""
    if target_rounds >= 8:
        ok, msg = verify_with_subprocess(schedule, target_rounds, verifier_path)
        if not ok:
            print(f"[ERROR] Verifier rejected SAT schedule: {msg}", file=sys.stderr)
            return False
        best_target = Path("results") / f"BEST_SCHEDULE_R{target_rounds}.json"
        atomic_write_json(best_target, schedule)
        print(f"[VERIFIED] {msg}")
        print(f"[SAVED] {best_target}")
    if out_path is not None:
        atomic_write_json(out_path, schedule)
        print(f"[SAVED] {out_path}")
    return True


def evaluate_schedule(
    rounds: list[list[list[int]]],
) -> tuple[int, list[int], list[int]]:
    """Compute exact total collisions, per-round colliding pair incidence, and b_g counts."""
    r_count = len(rounds)
    pair_rounds: dict[tuple[int, int], list[int]] = {}
    five_cnt = [0] * NUM_GOLFERS
    round_coll = [0] * r_count

    for r_idx, rnd in enumerate(rounds):
        if len(rnd) != NUM_GROUPS or sorted(len(g) for g in rnd) != [4, 4, 4, 4, 4, 5, 5, 5]:
            raise ValueError(f"Round {r_idx} does not have valid (4^5, 5^3) group sizes.")
        flat = sorted(x for grp in rnd for x in grp)
        if flat != list(range(NUM_GOLFERS)):
            raise ValueError(f"Round {r_idx} does not contain golfers 0..34 exactly once.")
        for grp in rnd:
            sz = len(grp)
            if sz == 5:
                for g in grp:
                    five_cnt[g] += 1
            for i in range(sz):
                u = grp[i]
                for j in range(i + 1, sz):
                    v = grp[j]
                    pair = (u, v) if u < v else (v, u)
                    pair_rounds.setdefault(pair, []).append(r_idx)

    total_coll = 0
    for occ_rounds in pair_rounds.values():
        if len(occ_rounds) > 1:
            total_coll += len(occ_rounds) - 1
            for r_idx in occ_rounds:
                round_coll[r_idx] += len(occ_rounds) - 1

    return total_coll, round_coll, five_cnt


def _encode_within_round_constraints(
    vpool: IDPool,
    clauses: list[list[int]],
    in_grp: list[list[list[int]]],
    rem: int,
) -> None:
    """Append exact assignment, (4^5 5^3) cardinality, and within-round symmetry breaking."""
    for r in range(rem):
        for g in range(NUM_GOLFERS):
            clauses.extend(
                CardEnc.equals(
                    lits=in_grp[r][g],
                    bound=1,
                    vpool=vpool,
                    encoding=EncType.pairwise,
                ).clauses
            )
        for m in range(NUM_GROUPS):
            cap = 4 if m < NUM_FOUR_GROUPS else 5
            clauses.extend(
                CardEnc.equals(
                    lits=[in_grp[r][g][m] for g in range(NUM_GOLFERS)],
                    bound=cap,
                    vpool=vpool,
                    encoding=EncType.seqcounter,
                ).clauses
            )
        clauses.append([in_grp[r][0][0], in_grp[r][0][5]])
        for m in (1, 2, 3, 4, 6, 7):
            clauses.append([-in_grp[r][0][m]])
        for m in (0, 1, 2, 3, 5, 6):
            prefix_has: list[int] = [in_grp[r][0][m]]
            for g in range(1, NUM_GOLFERS):
                prev_p = prefix_has[g - 1]
                cur = in_grp[r][g][m]
                p = vpool.id(f"lns_ph_{r}_{m}_{g}")
                clauses.append([-prev_p, p])
                clauses.append([-cur, p])
                clauses.append([-p, prev_p, cur])
                prefix_has.append(p)
                clauses.append([-in_grp[r][g][m + 1], prev_p])


def _solve_lns_neighborhood(
    cur_sched: list[list[list[int]]],
    drop_indices: list[int],
    timeout_sec: float = 15.0,
    max_five_cap: int = 7,
) -> tuple[str, list[list[list[int]]] | None, int]:
    """Re-solve dropped rounds via CaDiCaL 1.9.5 minimizing collisions <= current."""
    cur_sched = canonicalize_schedule(cur_sched)
    drop_set = set(drop_indices)
    kept_rounds = [rnd for r_idx, rnd in enumerate(cur_sched) if r_idx not in drop_set]
    dropped_orig = [cur_sched[r_idx] for r_idx in drop_indices]
    rem = len(drop_indices)

    cur_coll, _, _ = evaluate_schedule(cur_sched)
    fixed_coll, _, fixed_five = evaluate_schedule(kept_rounds) if kept_rounds else (0, [], [0] * NUM_GOLFERS)
    cur_drop_coll = cur_coll - fixed_coll

    # Precheck b_g slack compatibility
    rem_five_slack = 0
    for g in range(NUM_GOLFERS):
        if fixed_five[g] > max_five_cap:
            return "INFEASIBLE", None, cur_coll
        rem_five_slack += min(rem, max_five_cap - fixed_five[g])
    if rem_five_slack < 15 * rem:
        return "INFEASIBLE", None, cur_coll

    fixed_pair_counts: dict[tuple[int, int], int] = {}
    for rnd in kept_rounds:
        for grp in rnd:
            sz = len(grp)
            for i in range(sz):
                u = grp[i]
                for j in range(i + 1, sz):
                    v = grp[j]
                    pair = (u, v) if u < v else (v, u)
                    fixed_pair_counts[pair] = fixed_pair_counts.get(pair, 0) + 1

    vpool = IDPool()
    in_grp: list[list[list[int]]] = [
        [
            [vpool.id(f"lns_in_{r}_{g}_{m}") for m in range(NUM_GROUPS)]
            for g in range(NUM_GOLFERS)
        ]
        for r in range(rem)
    ]
    clauses: list[list[int]] = []
    _encode_within_round_constraints(vpool, clauses, in_grp, rem)

    # Exact b_g <= max_five_cap across dropped rounds
    for g in range(NUM_GOLFERS):
        rem_cap = max_five_cap - fixed_five[g]
        if rem_cap == 0:
            for r in range(rem):
                for m in range(NUM_FOUR_GROUPS, NUM_GROUPS):
                    clauses.append([-in_grp[r][g][m]])
        elif rem_cap < rem:
            five_lits = [
                in_grp[r][g][m]
                for r in range(rem)
                for m in range(NUM_FOUR_GROUPS, NUM_GROUPS)
            ]
            clauses.extend(
                CardEnc.atmost(
                    lits=five_lits,
                    bound=rem_cap,
                    vpool=vpool,
                    encoding=EncType.seqcounter,
                ).clauses
            )

    # Warm-start phases from dropped_orig across in_grp and pair indicators
    warm_phases: list[int] = []
    drop_pairs: list[set[tuple[int, int]]] = []
    for r, rnd in enumerate(dropped_orig):
        grp_map: dict[int, int] = {}
        ps: set[tuple[int, int]] = set()
        for m, grp in enumerate(rnd):
            sz = len(grp)
            for i in range(sz):
                u = grp[i]
                grp_map[u] = m
                for j in range(i + 1, sz):
                    v = grp[j]
                    ps.add((u, v) if u < v else (v, u))
        drop_pairs.append(ps)
        for g in range(NUM_GOLFERS):
            gm = grp_map[g]
            for m in range(NUM_GROUPS):
                warm_phases.append(in_grp[r][g][m] if m == gm else -in_grp[r][g][m])

    # Exact extra collision indicator literals across the dropped rounds
    extra_coll_lits: list[int] = []
    for u in range(NUM_GOLFERS):
        for v in range(u + 1, NUM_GOLFERS):
            fc = fixed_pair_counts.get((u, v), 0)
            tog_vars = [vpool.id(f"lns_tog_{r}_{u}_{v}") for r in range(rem)]
            hit_cnt = 0
            for r in range(rem):
                tv = tog_vars[r]
                is_hit = (u, v) in drop_pairs[r]
                if is_hit:
                    hit_cnt += 1
                warm_phases.append(tv if is_hit else -tv)
                for m in range(NUM_GROUPS):
                    clauses.append([-in_grp[r][u][m], -in_grp[r][v][m], tv])
            if fc >= 1:
                extra_coll_lits.extend(tog_vars)
            elif rem == 2:
                dup = vpool.id(f"lns_dup_{u}_{v}")
                clauses.append([-tog_vars[0], -tog_vars[1], dup])
                warm_phases.append(dup if hit_cnt >= 2 else -dup)
                extra_coll_lits.append(dup)
            elif rem == 3:
                dup_ge2 = vpool.id(f"lns_dup2_{u}_{v}")
                dup_ge3 = vpool.id(f"lns_dup3_{u}_{v}")
                clauses.append([-tog_vars[0], -tog_vars[1], dup_ge2])
                clauses.append([-tog_vars[0], -tog_vars[2], dup_ge2])
                clauses.append([-tog_vars[1], -tog_vars[2], dup_ge2])
                clauses.append([-tog_vars[0], -tog_vars[1], -tog_vars[2], dup_ge3])
                warm_phases.append(dup_ge2 if hit_cnt >= 2 else -dup_ge2)
                warm_phases.append(dup_ge3 if hit_cnt >= 3 else -dup_ge3)
                extra_coll_lits.append(dup_ge2)
                extra_coll_lits.append(dup_ge3)
            else:
                for i in range(rem):
                    for j in range(i + 1, rem):
                        dup = vpool.id(f"lns_dup_{i}_{j}_{u}_{v}")
                        clauses.append([-tog_vars[i], -tog_vars[j], dup])
                        both_hit = ((u, v) in drop_pairs[i]) and ((u, v) in drop_pairs[j])
                        warm_phases.append(dup if both_hit else -dup)
                        extra_coll_lits.append(dup)

    ubound = max(0, cur_drop_coll)
    tot = ITotalizer(lits=extra_coll_lits, ubound=ubound, top_id=vpool.top)
    clauses.extend(tot.cnf.clauses)

    # Block exact permutations of the dropped_orig assignment when searching plateau ties
    block_clauses: list[list[int]] = []
    for perm in itertools.permutations(dropped_orig):
        b_clause: list[int] = []
        for r_slot, rnd in enumerate(perm):
            for m, grp in enumerate(rnd):
                for g in grp:
                    b_clause.append(-in_grp[r_slot][g][m])
        block_clauses.append(b_clause)

    def decode_model(model: list[int]) -> tuple[list[list[list[int]]], int]:
        pos = {lit for lit in model if lit > 0}
        new_dropped: list[list[list[int]]] = []
        for r in range(rem):
            groups: list[list[int]] = [[] for _ in range(NUM_GROUPS)]
            for g in range(NUM_GOLFERS):
                for m in range(NUM_GROUPS):
                    if in_grp[r][g][m] in pos:
                        groups[m].append(g)
                        break
            new_dropped.append(groups)
        cand = list(cur_sched)
        for slot, r_orig in enumerate(drop_indices):
            cand[r_orig] = new_dropped[slot]
        cand = canonicalize_schedule(cand)
        c_val, _, _ = evaluate_schedule(cand)
        return cand, c_val

    solver = Cadical195(bootstrap_with=clauses)
    best_sched: list[list[list[int]]] | None = None
    best_coll = cur_coll
    t_now = time.monotonic()
    deadline = t_now + timeout_sec

    try:
        # Phase 0: Fast probe for 0 collisions when kept rounds have 0 internal collisions
        if fixed_coll == 0 and cur_drop_coll > 1 and len(tot.rhs) > 0:
            zero_deadline = min(deadline, time.monotonic() + min(0.5, 0.1 * timeout_sec))
            res0: bool | None = None
            while time.monotonic() < zero_deadline:
                solver.conf_budget(2500)
                res0 = solver.solve_limited(assumptions=[-tot.rhs[0]])
                if res0 is not None:
                    break
            if res0 is True:
                model = solver.get_model()
                assert model is not None
                cand, new_coll = decode_model(model)
                if new_coll == 0:
                    return "IMPROVED", cand, 0
                best_coll = new_coll
                best_sched = cand

        # Phase 1: Seek strictly lower collision counts (warm-started from dropped_orig)
        plateau_reserve = max(1.5, 0.4 * timeout_sec) if cur_drop_coll > 0 else 0.0
        improve_deadline = max(time.monotonic(), deadline - plateau_reserve)
        target_drop = (best_coll - fixed_coll) - 1
        solver.set_phases(warm_phases)

        while target_drop >= 0 and target_drop < len(tot.rhs) and time.monotonic() < improve_deadline:
            assump = [-tot.rhs[target_drop]]
            res: bool | None = None
            while time.monotonic() < improve_deadline:
                solver.conf_budget(2500)
                res = solver.solve_limited(assumptions=assump)
                if res is not None:
                    break
            if res is True:
                model = solver.get_model()
                assert model is not None
                cand, new_coll = decode_model(model)
                if new_coll < best_coll or best_sched is None:
                    best_coll = new_coll
                    best_sched = cand
                if best_coll == 0:
                    return "IMPROVED", best_sched, 0
                target_drop = (best_coll - fixed_coll) - 1
            else:
                break

        if best_sched is not None and best_coll < cur_coll:
            return "IMPROVED", best_sched, best_coll

        # Phase 2: Equal-collision plateau move (block current assignment, restore warm phases)
        if time.monotonic() < deadline:
            for bc in block_clauses:
                solver.add_clause(bc)
            solver.set_phases(warm_phases)
            assump = [-tot.rhs[cur_drop_coll]] if cur_drop_coll < len(tot.rhs) else []
            res = None
            while time.monotonic() < deadline:
                solver.conf_budget(2500)
                res = solver.solve_limited(assumptions=assump)
                if res is not None:
                    break
            if res is True:
                model = solver.get_model()
                assert model is not None
                cand, new_coll = decode_model(model)
                if new_coll <= cur_coll:
                    return ("IMPROVED" if new_coll < cur_coll else "PLATEAU"), cand, new_coll
            elif res is False:
                return "UNSAT_PLATEAU", None, cur_coll
    finally:
        tot.delete()
        solver.delete()

    return "TIMEOUT", None, cur_coll


def run_lns(
    schedule_path: Path,
    lns_rounds: int = 600,
    timeout_per_attempt: float = 15.0,
    lns_time_sec: float | None = None,
    seed: int = 42,
    out_path: Path | None = None,
    verifier_path: Path = Path("verifier/verify_sgp.py"),
) -> int:
    """Run SAT-guided Large Neighborhood Search over an initial schedule."""
    if not schedule_path.exists():
        print(f"LNS schedule file not found: {schedule_path}", file=sys.stderr)
        return 1
    raw = json.loads(schedule_path.read_text(encoding="utf-8"))
    init_rounds = raw["rounds"] if isinstance(raw, dict) and "rounds" in raw else raw
    cur_sched = canonicalize_schedule(init_rounds)
    target_rounds = len(cur_sched)
    cur_coll, round_coll, five_cnt = evaluate_schedule(cur_sched)

    if any(b > 7 for b in five_cnt) and target_rounds == 9:
        print(f"[ERROR] Initial schedule violates b_g <= 7 (max={max(five_cnt)}).", file=sys.stderr)
        return 1

    start_coll = cur_coll
    best_sched = cur_sched
    best_coll = cur_coll
    t_start = time.monotonic()
    overall_deadline = (
        None if (lns_time_sec is None or lns_time_sec <= 0) else (t_start + lns_time_sec)
    )

    print(
        f"LNS_START file={schedule_path} R={target_rounds} start_coll={start_coll} "
        f"lns_rounds={lns_rounds} timeout_per_attempt={timeout_per_attempt:.1f}s"
        + (f" time_limit={lns_time_sec:.1f}s" if lns_time_sec is not None else "")
    )

    if cur_coll == 0:
        ok = handle_sat_success(cur_sched, target_rounds, out_path, verifier_path)
        print(f"LNS_SUMMARY iters=0 start_coll=0 best_coll=0 zero_hit={str(ok).lower()} elapsed=0.00s")
        return 0 if ok else 1

    rng = random.Random(seed)
    stagnant = 0
    iters_done = 0
    recent_drops: list[tuple[int, ...]] = []

    for it in range(1, lns_rounds + 1):
        if overall_deadline is not None and time.monotonic() >= overall_deadline:
            break
        iters_done = it
        _, round_coll, _ = evaluate_schedule(cur_sched)
        ranked = sorted(
            range(target_rounds),
            key=lambda r: (-round_coll[r], rng.random()),
        )

        # Drop 2 (or 3) rounds with highest collisions, switching to random subsets when stuck
        if stagnant < 2 and it % 5 != 0:
            drop_k = 3 if (stagnant == 1 or it % 4 == 0) and target_rounds >= 3 else 2
            drop_indices = sorted(ranked[:drop_k])
            if tuple(drop_indices) in recent_drops:
                # Pick worst colliding round + another colliding/random round
                r0 = ranked[0]
                pool_other = [r for r in range(target_rounds) if r != r0]
                others = sorted(rng.sample(pool_other, drop_k - 1))
                drop_indices = sorted([r0] + others)
        else:
            drop_k = 3 if (stagnant >= 4 or rng.random() < 0.35) and target_rounds >= 3 else 2
            if round_coll[ranked[0]] > 0 and rng.random() < 0.65:
                r0 = ranked[0]
                others = rng.sample([r for r in range(target_rounds) if r != r0], drop_k - 1)
                drop_indices = sorted([r0] + others)
            else:
                drop_indices = sorted(rng.sample(range(target_rounds), drop_k))

        recent_drops.append(tuple(drop_indices))
        if len(recent_drops) > 6:
            recent_drops.pop(0)

        attempt_timeout = timeout_per_attempt
        if overall_deadline is not None:
            attempt_timeout = min(timeout_per_attempt, max(0.5, overall_deadline - time.monotonic()))

        t_step = time.monotonic()
        status, cand_sched, new_coll = _solve_lns_neighborhood(
            cur_sched,
            drop_indices=drop_indices,
            timeout_sec=attempt_timeout,
            max_five_cap=min(target_rounds, 34 - 3 * target_rounds),
        )
        dt = time.monotonic() - t_step

        if cand_sched is not None and new_coll <= cur_coll:
            cur_sched = cand_sched
            improved_cur = new_coll < cur_coll
            cur_coll = new_coll
            if new_coll < best_coll:
                best_coll = new_coll
                best_sched = cand_sched
                stagnant = 0
                print(
                    f"[LNS iter={it}] NEW_BEST coll={best_coll} drop={drop_indices} "
                    f"status={status} dt={dt:.2f}s"
                )
            elif improved_cur:
                stagnant = 0
                print(
                    f"[LNS iter={it}] IMPROVED coll={cur_coll} drop={drop_indices} dt={dt:.2f}s"
                )
            else:
                stagnant += 1
                if it <= 5 or it % 10 == 0:
                    print(
                        f"[LNS iter={it}] PLATEAU coll={cur_coll} drop={drop_indices} dt={dt:.2f}s"
                    )

            if cur_coll == 0:
                ok = handle_sat_success(cur_sched, target_rounds, out_path, verifier_path)
                elapsed = time.monotonic() - t_start
                print(
                    f"LNS_SUMMARY iters={iters_done} start_coll={start_coll} best_coll=0 "
                    f"zero_hit={str(ok).lower()} elapsed={elapsed:.2f}s"
                )
                return 0 if ok else 1
        else:
            stagnant += 1
            if stagnant >= 6 and best_coll < cur_coll:
                cur_sched = best_sched
                cur_coll = best_coll
                stagnant = 2
            if it <= 5 or it % 10 == 0:
                print(
                    f"[LNS iter={it}] {status} coll={cur_coll} best={best_coll} "
                    f"drop={drop_indices} dt={dt:.2f}s"
                )

    elapsed = time.monotonic() - t_start
    print(
        f"LNS_SUMMARY iters={iters_done} start_coll={start_coll} best_coll={best_coll} "
        f"zero_hit=false elapsed={elapsed:.2f}s"
    )
    return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="CaDiCaL 1.9.5 exact SAT suffix finisher for (35, 4^5 5^3)."
    )
    parser.add_argument("--prefix", type=Path, default=None, help="Single prefix JSON path.")
    parser.add_argument(
        "--take-rounds",
        type=int,
        default=None,
        help="Use only the first k rounds of --prefix (e.g., 6 for R=8 positive control).",
    )
    parser.add_argument(
        "--prefixes",
        type=Path,
        default=None,
        help="JSONL file of exported prefixes.",
    )
    parser.add_argument(
        "--target-rounds",
        type=int,
        default=9,
        help="Target total rounds R (default 9).",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=8,
        help="Parallel worker processes for --prefixes mode (default 8).",
    )
    parser.add_argument(
        "--timeout-per-prefix",
        type=float,
        default=30.0,
        help="CaDiCaL solve timeout in seconds per prefix (default 30).",
    )
    parser.add_argument(
        "--max-prefixes",
        type=int,
        default=None,
        help="Optional cap on number of prefixes to test in batch mode.",
    )
    parser.add_argument(
        "--max-five-cap",
        type=int,
        default=None,
        help="Optional override for b_g cap (default 7 for R=9).",
    )
    parser.add_argument(
        "--lns",
        type=Path,
        default=None,
        help="Initial schedule JSON path for SAT-guided Large Neighborhood Search.",
    )
    parser.add_argument(
        "--lns-rounds",
        type=int,
        default=600,
        help="Maximum LNS iterations (default 600).",
    )
    parser.add_argument(
        "--lns-timeout",
        type=float,
        default=15.0,
        help="CaDiCaL timeout budget in seconds per LNS neighborhood (default 15).",
    )
    parser.add_argument(
        "--lns-time",
        type=float,
        default=None,
        help="Optional overall wall-clock budget in seconds for LNS loop.",
    )
    parser.add_argument("--seed", type=int, default=42, help="PRNG seed for LNS.")
    parser.add_argument("--out", type=Path, default=None, help="Output JSON path on SAT hit.")
    parser.add_argument(
        "--verifier",
        type=Path,
        default=Path("verifier/verify_sgp.py"),
        help="Path to verify_sgp.py.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)

    if args.lns is not None:
        return run_lns(
            schedule_path=args.lns,
            lns_rounds=args.lns_rounds,
            timeout_per_attempt=args.lns_timeout,
            lns_time_sec=args.lns_time,
            seed=args.seed,
            out_path=args.out,
            verifier_path=args.verifier,
        )

    if args.prefixes is not None:
        if not args.prefixes.exists():
            print(f"Prefixes file not found: {args.prefixes}", file=sys.stderr)
            return 1
        records = load_prefixes_jsonl(args.prefixes)
        if args.max_prefixes is not None:
            records = records[: args.max_prefixes]
        if not records:
            print("SAT_BATCH total=0 sat=0 unsat=0 timeout=0")
            return 0

        t_start = time.monotonic()
        tasks = [
            (
                i,
                rec["rounds"],
                args.target_rounds,
                args.timeout_per_prefix,
                args.max_five_cap,
            )
            for i, rec in enumerate(records)
        ]

        counts = {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0}
        by_k: dict[int, dict[str, int]] = {}
        hit_sched: list[list[list[int]]] | None = None

        max_workers = max(1, min(args.workers, len(tasks)))
        with ProcessPoolExecutor(max_workers=max_workers) as pool:
            futures = {pool.submit(_worker_solve_task, t): t[0] for t in tasks}
            for fut in as_completed(futures):
                idx, status, sched, stats = fut.result()
                k_val = int(stats.get("k", records[idx]["k"]))
                counts[status] += 1
                by_k.setdefault(k_val, {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0})[status] += 1

                if status == "SAT" and sched is not None:
                    hit_sched = sched
                    for rem_fut in futures:
                        rem_fut.cancel()
                    break

        elapsed = time.monotonic() - t_start
        print(
            f"SAT_BATCH total={len(tasks)} evaluated={sum(counts.values())} "
            f"sat={counts['SAT']} unsat={counts['UNSAT']} timeout={counts['TIMEOUT']} "
            f"elapsed={elapsed:.2f}s by_k={by_k}"
        )
        if hit_sched is not None:
            ok = handle_sat_success(
                hit_sched, args.target_rounds, args.out, args.verifier
            )
            return 0 if ok else 1
        return 0

    # Single-prefix or standalone k=0 mode
    prefix_rounds: list[list[list[int]]] = []
    if args.prefix is not None:
        raw = json.loads(args.prefix.read_text(encoding="utf-8"))
        if isinstance(raw, dict) and "rounds" in raw:
            prefix_rounds = raw["rounds"]
        else:
            prefix_rounds = raw
        if args.take_rounds is not None:
            prefix_rounds = prefix_rounds[: args.take_rounds]

    status, sched, stats = solve_prefix_sat(
        prefix_rounds,
        target_rounds=args.target_rounds,
        timeout_sec=args.timeout_per_prefix,
        max_five_cap=args.max_five_cap,
    )
    print(
        f"SAT_SINGLE k={stats.get('k', len(prefix_rounds))} "
        f"target={args.target_rounds} status={status} "
        f"elapsed={stats.get('elapsed', 0.0):.3f}s "
        f"vars={stats.get('vars', 0)} clauses={stats.get('clauses', 0)}"
    )
    if status == "SAT" and sched is not None:
        ok = handle_sat_success(sched, args.target_rounds, args.out, args.verifier)
        return 0 if ok else 1
    return 0 if status in ("UNSAT", "TIMEOUT") else 1


if __name__ == "__main__":
    raise SystemExit(main())
