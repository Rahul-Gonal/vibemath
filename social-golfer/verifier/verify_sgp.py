#!/usr/bin/env python3
"""Independent exact verifier for Adjacent-Size Social Golfer (35, 4^5 5^3).

Pure Python 3 standard library only.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

NUM_GOLFERS = 35
NUM_GROUPS = 8
EXPECTED_GROUP_SIZES = [4, 4, 4, 4, 4, 5, 5, 5]
TOTAL_PAIRS = NUM_GOLFERS * (NUM_GOLFERS - 1) // 2  # 595
PAIRS_PER_ROUND = 5 * 6 + 3 * 10  # 60


def verify_schedule_data(
    data: Any,
    expected_rounds: int | None = None,
) -> tuple[bool, str, dict[str, int]]:
    """Validate a decoded JSON schedule against all (35, 4^5 5^3) rules.

    Returns (ok, message, stats).
    """
    if not isinstance(data, list) or len(data) < 1:
        return False, "Schedule must be a non-empty JSON list of rounds.", {}

    num_rounds = len(data)
    if expected_rounds is not None and num_rounds != expected_rounds:
        return (
            False,
            f"Expected {expected_rounds} rounds, found {num_rounds}.",
            {},
        )

    seen_pair: dict[tuple[int, int], int] = {}
    five_counts = [0] * NUM_GOLFERS

    for r_idx, round_groups in enumerate(data):
        if not isinstance(round_groups, list) or len(round_groups) != NUM_GROUPS:
            return (
                False,
                f"Round {r_idx}: must be a list of {NUM_GROUPS} groups.",
                {},
            )

        group_sizes: list[int] = []
        flat_golfers: list[int] = []

        for g_idx, group in enumerate(round_groups):
            if not isinstance(group, list):
                return (
                    False,
                    f"Round {r_idx} group {g_idx}: must be a list of ints.",
                    {},
                )
            for member in group:
                if not isinstance(member, int) or isinstance(member, bool):
                    return (
                        False,
                        f"Round {r_idx} group {g_idx}: non-integer golfer ID {member!r}.",
                        {},
                    )
            group_sizes.append(len(group))
            flat_golfers.extend(group)

        if sorted(group_sizes) != EXPECTED_GROUP_SIZES:
            return (
                False,
                (
                    f"Round {r_idx}: sorted group sizes {sorted(group_sizes)} "
                    f"!= {EXPECTED_GROUP_SIZES}."
                ),
                {},
            )

        if sorted(flat_golfers) != list(range(NUM_GOLFERS)):
            return (
                False,
                (
                    f"Round {r_idx}: flattened golfer IDs do not match "
                    f"0..{NUM_GOLFERS - 1} exactly once."
                ),
                {},
            )

        for group in round_groups:
            if len(group) == 5:
                for g in group:
                    five_counts[g] += 1
            n = len(group)
            for i in range(n):
                u = group[i]
                for j in range(i + 1, n):
                    v = group[j]
                    pair = (u, v) if u < v else (v, u)
                    if pair in seen_pair:
                        prev_r = seen_pair[pair]
                        return (
                            False,
                            (
                                f"Collision: pair {pair} appears in rounds "
                                f"{prev_r} and {r_idx}."
                            ),
                            {},
                        )
                    seen_pair[pair] = r_idx

    stats = {
        "rounds": num_rounds,
        "pairs_covered": len(seen_pair),
        "total_pairs": TOTAL_PAIRS,
        "min_five_groups": min(five_counts),
        "max_five_groups": max(five_counts),
    }
    summary = (
        f"VALID rounds={stats['rounds']} "
        f"pairs_covered={stats['pairs_covered']}/{TOTAL_PAIRS} "
        f"min_five_groups={stats['min_five_groups']} "
        f"max_five_groups={stats['max_five_groups']}"
    )
    return True, summary, stats


def verify_schedule_file(
    path: Path,
    expected_rounds: int | None = None,
) -> tuple[bool, str, dict[str, int]]:
    """Load a JSON schedule file and verify it."""
    try:
        raw_text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return False, f"Failed to read {path}: {exc}", {}

    try:
        data = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        return False, f"Invalid JSON in {path}: {exc}", {}

    return verify_schedule_data(data, expected_rounds=expected_rounds)


def _build_valid_two_round_schedule() -> list[list[list[int]]]:
    """Construct a synthetic collision-free 2-round (35, 4^5 5^3) schedule."""
    round0 = [
        [0, 1, 2, 3],
        [4, 5, 6, 7],
        [8, 9, 10, 11],
        [12, 13, 14, 15],
        [16, 17, 18, 19],
        [20, 21, 22, 23, 24],
        [25, 26, 27, 28, 29],
        [30, 31, 32, 33, 34],
    ]
    round1 = [
        [17, 22, 27, 32],
        [2, 6, 18, 23],
        [10, 14, 28, 33],
        [3, 11, 19, 29],
        [7, 15, 24, 34],
        [0, 4, 8, 20, 25],
        [1, 12, 16, 21, 30],
        [5, 9, 13, 26, 31],
    ]
    return [round0, round1]


def run_self_test() -> int:
    """Run built-in positive and negative verification self-tests."""
    valid_sched = _build_valid_two_round_schedule()
    ok, msg, stats = verify_schedule_data(valid_sched, expected_rounds=2)
    if not ok or stats.get("pairs_covered") != 120:
        print(f"SELF-TEST FAIL (positive 2-round): {msg}", file=sys.stderr)
        return 1
    print(f"[PASS] positive 2-round: {msg}")

    # Negative 1: duplicate ID in round
    neg_dup = [
        [list(g) for g in valid_sched[0]],
        [list(g) for g in valid_sched[1]],
    ]
    neg_dup[0][7][4] = 33  # duplicate 33, missing 34
    ok, msg, _ = verify_schedule_data(neg_dup)
    if ok:
        print("SELF-TEST FAIL (duplicate ID): expected failure", file=sys.stderr)
        return 1
    print(f"[PASS] negative duplicate ID rejected: {msg}")

    # Negative 2: wrong group size [4,4,4,4,5,5,5,5]
    neg_size = [
        [
            [0, 1, 2, 3],
            [4, 5, 6, 7],
            [8, 9, 10, 11],
            [12, 13, 14, 15],
            [16, 17, 18, 19, 20],
            [21, 22, 23, 24, 25],
            [26, 27, 28, 29, 30],
            [31, 32, 33, 34, 0],
        ],
    ]
    ok, msg, _ = verify_schedule_data(neg_size)
    if ok:
        print("SELF-TEST FAIL (wrong group size): expected failure", file=sys.stderr)
        return 1
    print(f"[PASS] negative wrong group size rejected: {msg}")

    # Negative 3: repeated pair across rounds (swap 0 and 12 in round1 -> (0, 1) repeats)
    neg_pair = [
        [list(g) for g in valid_sched[0]],
        [list(g) for g in valid_sched[1]],
    ]
    neg_pair[1][5] = [12, 4, 8, 20, 25]
    neg_pair[1][6] = [1, 0, 16, 21, 30]
    ok, msg, _ = verify_schedule_data(neg_pair)
    if ok or "Collision:" not in msg:
        print(f"SELF-TEST FAIL (repeated pair): got ok={ok}, msg={msg}", file=sys.stderr)
        return 1
    print(f"[PASS] negative repeated pair rejected: {msg}")

    # Negative 4: non-integer ID (string and bool)
    neg_nonint = [
        [list(g) for g in valid_sched[0]],
    ]
    neg_nonint[0][0][0] = "0"  # type: ignore[assignment]
    ok, msg, _ = verify_schedule_data(neg_nonint)
    if ok:
        print("SELF-TEST FAIL (non-integer string ID): expected failure", file=sys.stderr)
        return 1
    print(f"[PASS] negative non-integer string ID rejected: {msg}")

    neg_bool = [
        [list(g) for g in valid_sched[0]],
    ]
    neg_bool[0][0][0] = False  # type: ignore[assignment]
    ok, msg, _ = verify_schedule_data(neg_bool)
    if ok:
        print("SELF-TEST FAIL (bool ID): expected failure", file=sys.stderr)
        return 1
    print(f"[PASS] negative bool ID rejected: {msg}")

    print("ALL VERIFIER SELF-TESTS PASSED")
    return 0


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Verify Adjacent-Size Social Golfer (35, 4^5 5^3) JSON schedule."
    )
    parser.add_argument(
        "schedule",
        nargs="?",
        help="Path to JSON schedule file.",
    )
    parser.add_argument(
        "--expected-rounds",
        type=int,
        default=None,
        help="Require exact number of rounds R.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run internal positive and negative verification self-tests.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.self_test:
        return run_self_test()
    if not args.schedule:
        print("Error: schedule path is required unless --self-test is given.", file=sys.stderr)
        return 2

    ok, msg, _ = verify_schedule_file(
        Path(args.schedule),
        expected_rounds=args.expected_rounds,
    )
    if ok:
        print(msg)
        return 0
    print(f"INVALID: {msg}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
