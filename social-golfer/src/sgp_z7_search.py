#!/usr/bin/env python3
"""Exact Z_7 cyclic 7-round generator and 2-round R=9 CaDiCaL 1.9.5 finisher.

Partitions the 35 golfers as 5 orbits of size 7 (g = 7*orb + x, orb in 0..4, x in 0..6),
enumerates diverse, non-isomorphic valid Z_7 base rounds B_0 via CaDiCaL 1.9.5 such that:
  - B_0 + t mod 7 (t = 0..6) forms 7 pairwise collision-free rounds of (4^5, 5^3),
  - Each orbit places exact 3 golfers into groups 5..7 (so b_g = 3 for all 35 golfers),
and streams each unique 7-round prefix directly into the 2-round CaDiCaL 1.9.5 finisher
with exact b_g_rem <= 4 bounds targeting a 0-collision R=9 schedule.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
import itertools
import json
from pathlib import Path
import random
import sys
import time
from typing import Any

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

_SRC_DIR = Path(__file__).resolve().parent
if str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from sgp_sat_finisher import (  # noqa: E402
    NUM_FOUR_GROUPS,
    NUM_GOLFERS,
    NUM_GROUPS,
    analyze_prefix,
    canonicalize_schedule,
    handle_sat_success,
    solve_prefix_sat,
)

NUM_ORBITS = 5
ORBIT_SIZE = 7
NUM_DIFF_CLASSES = 5 * 3 + 10 * 7  # 85 total (15 intra-orbit + 70 cross-orbit)


def expand_z7_base_to_7_rounds(base_round: list[list[int]]) -> list[list[list[int]]]:
    """Shift a canonical base round by +t mod 7 (t = 0..6) within each of the 5 orbits."""
    rounds: list[list[list[int]]] = []
    for t in range(ORBIT_SIZE):
        rnd: list[list[int]] = []
        for grp in base_round:
            shifted = [7 * (g // ORBIT_SIZE) + ((g % ORBIT_SIZE + t) % ORBIT_SIZE) for g in grp]
            rnd.append(shifted)
        rounds.append(rnd)
    return canonicalize_schedule(rounds)


def verify_z7_prefix(rounds: list[list[list[int]]]) -> tuple[bool, str]:
    """Validate that rounds are 7 collision-free rounds with b_g == 3 for every golfer."""
    if len(rounds) != ORBIT_SIZE:
        return False, f"Expected 7 rounds, got {len(rounds)}."
    ok, reason, _, five_cnt, _ = analyze_prefix(rounds, target_rounds=9, max_five_cap=7)
    if not ok:
        return False, reason
    if any(b != 3 for b in five_cnt):
        return False, f"Expected b_g == 3 for all golfers, got min={min(five_cnt)} max={max(five_cnt)}."
    return True, "ok"


def _build_diff_classes() -> list[tuple[str, int, int, int]]:
    """Build the 85 Z_7 orbit-difference classes in deterministic order.

    Intra-orbit classes: ('intra', orb, orb, d) for orb in 0..4, d in 1..3.
    Cross-orbit classes: ('cross', o1, o2, d) for 0 <= o1 < o2 <= 4, d in 0..6.
    """
    classes: list[tuple[str, int, int, int]] = []
    for orb in range(NUM_ORBITS):
        for d in (1, 2, 3):
            classes.append(("intra", orb, orb, d))
    for o1 in range(NUM_ORBITS):
        for o2 in range(o1 + 1, NUM_ORBITS):
            for d in range(ORBIT_SIZE):
                classes.append(("cross", o1, o2, d))
    return classes


_DIFF_CLASSES = _build_diff_classes()
_PAIR_TO_CLASS: dict[tuple[int, int], int] = {}
for _cid, (_kind, _o1, _o2, _d) in enumerate(_DIFF_CLASSES):
    if _kind == "intra":
        for _x in range(ORBIT_SIZE):
            _u = ORBIT_SIZE * _o1 + _x
            _v = ORBIT_SIZE * _o1 + ((_x + _d) % ORBIT_SIZE)
            _pair = (_u, _v) if _u < _v else (_v, _u)
            _PAIR_TO_CLASS[_pair] = _cid
    else:
        for _x in range(ORBIT_SIZE):
            _u = ORBIT_SIZE * _o1 + _x
            _v = ORBIT_SIZE * _o2 + ((_x + _d) % ORBIT_SIZE)
            _pair = (_u, _v) if _u < _v else (_v, _u)
            _PAIR_TO_CLASS[_pair] = _cid

# Precompute how each (a in 1..6, opp in {-1, +1}) or orbit permutation maps classes?
# Wait: for fast canonicalization of the 85-bit "used_classes" vector under:
#   - multiplication by a in 1..6 mod 7: maps (o1, o2, d) -> (o1, o2, (a*d) % 7) (or inv/flip if o1 > o2)
#   - orbit permutation pi (S_5, size 120): preserves exact pair-graph isomorphism of the 7-round prefix.
_PAIR_INDEX_MAP: dict[tuple[int, int], int] = {
    (o1, o2): i
    for i, (o1, o2) in enumerate(itertools.combinations(range(NUM_ORBITS), 2))
}


def base_used_classes(base_round: list[list[int]]) -> list[int]:
    """Return sorted list of the 60 difference class IDs covered by base_round."""
    used: list[int] = []
    for grp in base_round:
        sz = len(grp)
        for i in range(sz):
            u = grp[i]
            for j in range(i + 1, sz):
                v = grp[j]
                pair = (u, v) if u < v else (v, u)
                used.append(_PAIR_TO_CLASS[pair])
    used.sort()
    return used


def canonical_z7_pairgraph_key(used_cids: list[int]) -> tuple[int, ...]:
    """Canonicalize the 7-round Z_7 uncovered-pair graph over Z_7^* scaling and S_5 orbit perms.

    Two Z_7 prefixes share identical uncovered edges (and b_g = 3 for all g) up to
    orbit permutation and affine scaling iff their canonical keys match.
    """
    intra_masks = [0] * NUM_ORBITS  # 3-bit mask per orbit (bits for d=1,2,3)
    cross_masks = [0] * 10  # 7-bit mask per unordered pair (o1, o2)

    for cid in used_cids:
        kind, o1, o2, d = _DIFF_CLASSES[cid]
        if kind == "intra":
            intra_masks[o1] |= 1 << (d - 1)
        else:
            cross_masks[_PAIR_INDEX_MAP[(o1, o2)]] |= 1 << d

    # Precompute intra-orbit counts for bucket pruning: an orbit perm must preserve
    # (popcount(intra), popcount sum of incident cross diffs)
    cross_deg = [0] * NUM_ORBITS
    for o1 in range(NUM_ORBITS):
        for o2 in range(o1 + 1, NUM_ORBITS):
            cnt = cross_masks[_PAIR_INDEX_MAP[(o1, o2)]].bit_count()
            cross_deg[o1] += cnt
            cross_deg[o2] += cnt

    orb_sigs = [(intra_masks[o].bit_count(), cross_deg[o], o) for o in range(NUM_ORBITS)]
    orb_sigs.sort()
    buckets: list[list[int]] = []
    for sig_val, group in itertools.groupby(orb_sigs, key=lambda x: (x[0], x[1])):
        _ = sig_val
        buckets.append([item[2] for item in group])

    # Generate only orbit permutations respecting equal (intra_count, cross_count) buckets
    valid_perms = [
        tuple(x for sub in prod for x in sub)
        for prod in itertools.product(*(itertools.permutations(b) for b in buckets))
    ]

    best_key: tuple[int, ...] | None = None
    for a in range(1, ORBIT_SIZE):
        for pi in valid_perms:
            # pi[new_o] = old_o
            # Map intra masks for new_o = 0..4
            im_list: list[int] = []
            for new_o in range(NUM_ORBITS):
                old_mask = intra_masks[pi[new_o]]
                new_mask = 0
                for d in (1, 2, 3):
                    if old_mask & (1 << (d - 1)):
                        nd = (a * d) % ORBIT_SIZE
                        nd_undir = min(nd, ORBIT_SIZE - nd)
                        new_mask |= 1 << (nd_undir - 1)
                im_list.append(new_mask)

            # Map cross masks for 0 <= new_o1 < new_o2 <= 4
            cm_list: list[int] = []
            for new_o1 in range(NUM_ORBITS):
                old_o1 = pi[new_o1]
                for new_o2 in range(new_o1 + 1, NUM_ORBITS):
                    old_o2 = pi[new_o2]
                    if old_o1 < old_o2:
                        old_mask = cross_masks[_PAIR_INDEX_MAP[(old_o1, old_o2)]]
                        flip = False
                    else:
                        old_mask = cross_masks[_PAIR_INDEX_MAP[(old_o2, old_o1)]]
                        flip = True
                    new_mask = 0
                    for d in range(ORBIT_SIZE):
                        if old_mask & (1 << d):
                            raw_d = (-d) % ORBIT_SIZE if flip else d
                            nd = (a * raw_d) % ORBIT_SIZE
                            new_mask |= 1 << nd
                    cm_list.append(new_mask)

            cand = tuple(im_list + cm_list)
            if best_key is None or cand < best_key:
                best_key = cand

    assert best_key is not None
    return best_key


class Z7BaseGenerator:
    """CaDiCaL 1.9.5 generator for diverse non-isomorphic Z_7 base rounds."""

    def __init__(self, seed: int = 42) -> None:
        self.rng = random.Random(seed)
        self.vpool = IDPool()
        self.in_grp: list[list[int]] = [
            [self.vpool.id(f"in_{g}_{m}") for m in range(NUM_GROUPS)]
            for g in range(NUM_GOLFERS)
        ]
        self.in_five: list[int] = [self.vpool.id(f"five_{g}") for g in range(NUM_GOLFERS)]
        self.class_used: list[int] = [
            self.vpool.id(f"cused_{cid}") for cid in range(NUM_DIFF_CLASSES)
        ]

        clauses: list[list[int]] = []

        # 1. Golfer assignment & in_five indicator equivalence
        for g in range(NUM_GOLFERS):
            clauses.extend(
                CardEnc.equals(
                    lits=self.in_grp[g],
                    bound=1,
                    vpool=self.vpool,
                    encoding=EncType.pairwise,
                ).clauses
            )
            for m in range(NUM_FOUR_GROUPS):
                clauses.append([-self.in_grp[g][m], -self.in_five[g]])
            for m in range(NUM_FOUR_GROUPS, NUM_GROUPS):
                clauses.append([-self.in_grp[g][m], self.in_five[g]])

        # 2. Exact group sizes per round: 4^5 5^3
        for m in range(NUM_GROUPS):
            cap = 4 if m < NUM_FOUR_GROUPS else 5
            clauses.extend(
                CardEnc.equals(
                    lits=[self.in_grp[g][m] for g in range(NUM_GOLFERS)],
                    bound=cap,
                    vpool=self.vpool,
                    encoding=EncType.seqcounter,
                ).clauses
            )

        # 3. Exactly 3 elements from each orbit in the three 5-groups (b_g = 3 for all g)
        for orb in range(NUM_ORBITS):
            clauses.extend(
                CardEnc.equals(
                    lits=[self.in_five[ORBIT_SIZE * orb + x] for x in range(ORBIT_SIZE)],
                    bound=3,
                    vpool=self.vpool,
                    encoding=EncType.seqcounter,
                ).clauses
            )

        # 4. Z_7 pair-difference uniqueness (at most 1 pair per difference class)
        class_pair_lits: list[list[int]] = [[] for _ in range(NUM_DIFF_CLASSES)]
        for (u, v), cid in _PAIR_TO_CLASS.items():
            p = self.vpool.id(f"pair_{u}_{v}")
            for m in range(NUM_GROUPS):
                clauses.append([-self.in_grp[u][m], -self.in_grp[v][m], p])
            # Also track converse: if pair is false in all groups? Not needed for correctness
            # since B_0 always has 60 pairs and <=1 per class implies class_used <=> OR_x p_x
            # once we forbid spurious class_used=1? Wait: we only need p_x -> class_used and
            # class_used -> OR p_x for accurate blocking! Actually we force sum(p_x) <= 1 AND
            # exact equivalence with class_used[cid] = OR p_x!
            clauses.append([-p, self.class_used[cid]])
            class_pair_lits[cid].append(p)

        for cid, plits in enumerate(class_pair_lits):
            clauses.extend(
                CardEnc.atmost(
                    lits=plits,
                    bound=1,
                    vpool=self.vpool,
                    encoding=EncType.pairwise,
                ).clauses
            )
            # Only needed direction if blocking [-class_used]: class_used=False must forbid plits
            # (covered by [-p, class_used]). Adding [-class_used] + plits ensures class_used=True
            # only when some pair in cid is actually paired, making positive assumptions accurate!
            clauses.append([-self.class_used[cid], *plits])

        # 5. Symmetry breaking on B_0:
        # Fix golfer 0 (orb=0, x=0) in group 5 via shift & 5-group relabeling,
        # and order min golfer ID within 4-groups 0..4 and 5-groups 5..7.
        clauses.append([self.in_grp[0][5]])
        for m in (0, 1, 2, 3, 4, 6, 7):
            clauses.append([-self.in_grp[0][m]])

        for m in (0, 1, 2, 3, 5, 6):
            prefix_has: list[int] = [self.in_grp[0][m]]
            for g in range(1, NUM_GOLFERS):
                prev_p = prefix_has[g - 1]
                cur = self.in_grp[g][m]
                p = self.vpool.id(f"z7ph_{m}_{g}")
                clauses.append([-prev_p, p])
                clauses.append([-cur, p])
                clauses.append([-p, prev_p, cur])
                prefix_has.append(p)
                clauses.append([-self.in_grp[g][m + 1], prev_p])

        self.solver = Cadical195(bootstrap_with=clauses)
        self.seen_pairgraph_keys: set[tuple[int, ...]] = set()
        self.exhausted = False

    def close(self) -> None:
        self.solver.delete()

    def _extract_model_round(self, model: list[int]) -> list[list[int]]:
        pos = {lit for lit in model if lit > 0}
        groups: list[list[int]] = [[] for _ in range(NUM_GROUPS)]
        for g in range(NUM_GOLFERS):
            for m in range(NUM_GROUPS):
                if self.in_grp[g][m] in pos:
                    groups[m].append(g)
                    break
        return canonicalize_schedule([groups])[0]

    def _block_used_classes(self, used_cids: list[int]) -> None:
        # Block all base rounds sharing identical 60 used difference classes (modulo a in 1..6).
        for a in range(1, ORBIT_SIZE):
            mapped: list[int] = []
            for cid in used_cids:
                kind, o1, o2, d = _DIFF_CLASSES[cid]
                if kind == "intra":
                    nd = (a * d) % ORBIT_SIZE
                    nd_u = min(nd, ORBIT_SIZE - nd)
                    # Lookup mapped class ID directly from canonical representative pair
                    u = ORBIT_SIZE * o1
                    v = ORBIT_SIZE * o1 + nd_u
                    mapped.append(_PAIR_TO_CLASS[(u, v)])
                else:
                    nd = (a * d) % ORBIT_SIZE
                    u = ORBIT_SIZE * o1
                    v = ORBIT_SIZE * o2 + nd
                    mapped.append(_PAIR_TO_CLASS[(u, v)])
            self.solver.add_clause([-self.class_used[mc] for mc in mapped])

    def next_unique_base(
        self, deadline: float | None = None
    ) -> tuple[list[list[int]], list[list[list[int]]], tuple[int, ...]] | None:
        """Enumerate next non-isomorphic Z_7 base round and its 7-round expansion."""
        if self.exhausted:
            return None

        attempts = 0
        while True:
            if deadline is not None and time.monotonic() >= deadline:
                return None

            assumptions: list[int] = []
            # Use randomized difference-class probing early in each attempt to force diversity;
            # fall back to unconstrained solve if a probe is infeasible within budget.
            if attempts % 3 != 2:
                sampled = self.rng.sample(range(NUM_DIFF_CLASSES), 6)
                for i, cid in enumerate(sampled):
                    assumptions.append(self.class_used[cid] if i < 2 else -self.class_used[cid])

            if not assumptions:
                while True:
                    if deadline is not None and time.monotonic() >= deadline:
                        return None
                    self.solver.conf_budget(5000)
                    res = self.solver.solve_limited()
                    if res is not None:
                        break
            else:
                self.solver.conf_budget(2500)
                res = self.solver.solve_limited(assumptions=assumptions)
                if res is None:
                    attempts += 1
                    continue
            if res is False:
                if assumptions:
                    attempts += 1
                    continue
                self.exhausted = True
                return None

            model = self.solver.get_model()
            assert model is not None
            base_round = self._extract_model_round(model)
            used_cids = base_used_classes(base_round)
            self._block_used_classes(used_cids)

            key = canonical_z7_pairgraph_key(used_cids)
            if key in self.seen_pairgraph_keys:
                attempts += 1
                continue
            self.seen_pairgraph_keys.add(key)

            rounds7 = expand_z7_base_to_7_rounds(base_round)
            ok, reason = verify_z7_prefix(rounds7)
            if not ok:
                raise RuntimeError(f"Internal Z_7 generator produced invalid prefix: {reason}")
            return base_round, rounds7, key


def _finish_z7_worker(
    task: tuple[int, list[list[list[int]]], float],
) -> tuple[int, str, list[list[list[int]]] | None, dict[str, Any]]:
    idx, prefix7, timeout_sec = task
    status, sched, stats = solve_prefix_sat(
        prefix7,
        target_rounds=9,
        timeout_sec=timeout_sec,
        max_five_cap=7,
    )
    return idx, status, sched, stats


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Exact Z_7 cyclic 7-round generator + CaDiCaL 1.9.5 R=9 finisher."
    )
    parser.add_argument(
        "--time",
        type=float,
        default=30.0,
        help="Wall-clock budget in seconds (0 = unbounded up to --max-bases).",
    )
    parser.add_argument(
        "--max-bases",
        type=int,
        default=None,
        help="Optional maximum number of non-isomorphic Z_7 base rounds to test.",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=8,
        help="Parallel worker processes for 2-round R=9 CaDiCaL completion (default 8).",
    )
    parser.add_argument(
        "--finish-timeout",
        type=float,
        default=10.0,
        help="Timeout in seconds per 2-round completion test (default 10).",
    )
    parser.add_argument("--seed", type=int, default=42, help="PRNG seed for base diversification.")
    parser.add_argument(
        "--export-prefixes",
        type=Path,
        default=None,
        help="Optional JSONL path to record generated Z_7 7-round prefixes.",
    )
    parser.add_argument("--out", type=Path, default=None, help="Output JSON path on R=9 SAT hit.")
    parser.add_argument(
        "--verifier",
        type=Path,
        default=Path("verifier/verify_sgp.py"),
        help="Path to verify_sgp.py.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    t_start = time.monotonic()
    deadline = None if args.time <= 0 else (t_start + args.time)

    gen = Z7BaseGenerator(seed=args.seed)
    prefix_fh = None
    if args.export_prefixes is not None:
        args.export_prefixes.parent.mkdir(parents=True, exist_ok=True)
        prefix_fh = args.export_prefixes.open("w", encoding="utf-8")

    bases_generated = 0
    counts = {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0}
    hit_sched: list[list[list[int]]] | None = None
    in_flight: dict[Any, int] = {}
    max_workers = max(1, args.workers)

    try:
        with ProcessPoolExecutor(max_workers=max_workers) as pool:
            while True:
                # Top up queue cleanly without flooding way past deadline
                while (
                    len(in_flight) < max_workers * 2
                    and not gen.exhausted
                    and (args.max_bases is None or bases_generated < args.max_bases)
                    and (deadline is None or time.monotonic() < deadline)
                ):
                    item = gen.next_unique_base(deadline=deadline)
                    if item is None:
                        break
                    base_round, rounds7, key = item
                    idx = bases_generated
                    bases_generated += 1

                    if prefix_fh is not None:
                        rec = {
                            "k": 7,
                            "target_rounds": 9,
                            "z7_key": "_".join(str(v) for v in key),
                            "max_five_groups": 3,
                            "min_five_groups": 3,
                            "slack_sum": 70,
                            "base_round": base_round,
                            "rounds": rounds7,
                        }
                        prefix_fh.write(json.dumps(rec) + "\n")
                        prefix_fh.flush()

                    rem_time = (
                        args.finish_timeout
                        if deadline is None
                        else max(0.25, min(args.finish_timeout, deadline - time.monotonic()))
                    )
                    fut = pool.submit(_finish_z7_worker, (idx, rounds7, rem_time))
                    in_flight[fut] = idx

                if not in_flight:
                    break

                wait_timeout = 0.25 if deadline is None else max(0.05, deadline - time.monotonic())
                done_futs, _ = wait(in_flight.keys(), timeout=wait_timeout, return_when=FIRST_COMPLETED)

                for fut in done_futs:
                    in_flight.pop(fut, None)
                    _, status, sched, _stats = fut.result()
                    counts[status] += 1
                    if status == "SAT" and sched is not None:
                        hit_sched = sched
                        for rem_fut in list(in_flight):
                            rem_fut.cancel()
                        in_flight.clear()
                        break

                if hit_sched is not None:
                    break
                if deadline is not None and time.monotonic() >= deadline and not in_flight:
                    break
                if deadline is not None and time.monotonic() >= deadline:
                    # Wait briefly for already-started finish tasks or cancel unstarted ones
                    for rem_fut in list(in_flight):
                        rem_fut.cancel()
                    for rem_fut in list(in_flight):
                        if not rem_fut.cancelled() and rem_fut.done():
                            _, status, sched, _stats = rem_fut.result()
                            counts[status] += 1
                            if status == "SAT" and sched is not None and hit_sched is None:
                                hit_sched = sched
                    in_flight.clear()
                    break
    finally:
        gen.close()
        if prefix_fh is not None:
            prefix_fh.close()

    elapsed = time.monotonic() - t_start
    tested = sum(counts.values())
    print(
        f"Z7_SUMMARY bases_found={bases_generated} bases_tested={tested} "
        f"sat={counts['SAT']} unsat={counts['UNSAT']} timeout={counts['TIMEOUT']} "
        f"elapsed={elapsed:.2f}s"
    )
    if hit_sched is not None:
        ok = handle_sat_success(hit_sched, 9, args.out, args.verifier)
        return 0 if ok else 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
