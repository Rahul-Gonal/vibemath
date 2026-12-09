#!/usr/bin/env python3
"""Comprehensive verification suite covering Gates 1-5 for Conjecture 189."""

from __future__ import annotations

import json
import os
import stat
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT / "verifier"))

from src.cegar_sat import OracleBridge, solve_single_task, verify_blocking_log  # noqa: E402
from verifier import verify_189  # noqa: E402


BUILD_DIR = REPO_ROOT / "build"
VERIFIER_PATH = REPO_ROOT / "verifier" / "verify_189.py"


def gate1_verifier_locked_and_selftest() -> None:
    print("\n=== Gate 1: Verifier Lock & Self-Test ===")
    mode = stat.S_IMODE(VERIFIER_PATH.stat().st_mode)
    assert (mode & 0o222) == 0, f"verifier/verify_189.py must be read-only (mode {oct(mode)})"
    p = subprocess.run(
        [sys.executable, str(VERIFIER_PATH), "--self-test"],
        text=True,
        capture_output=True,
        check=False,
    )
    assert p.returncode == 0, f"Verifier self-test failed:\n{p.stdout}\n{p.stderr}"
    print(f"  [OK] Locked mode={oct(mode)}, {p.stdout.strip()}")


def gate2_bruteforce_soundness() -> None:
    print("\n=== Gate 2: Brute-Force Encoding Soundness (n = 5, 6, 7) ===")
    bf_bin = BUILD_DIR / "bruteforce_check"
    assert bf_bin.exists(), f"Missing {bf_bin}; build it first"
    p = subprocess.run([str(bf_bin)], text=True, capture_output=True, check=True)

    # Parse brute-force table: n D s min_diam deg_sorted_feas deg_sorted_nt canon_feas canon_nt
    bf_table: Dict[Tuple[int, int, int, int], Tuple[int, int, int, int]] = {}
    for line in p.stdout.strip().splitlines():
        n, D, s, md, dsf, dsnt, cf, cnt = (int(x) for x in line.split())
        bf_table[(n, D, s, md)] = (dsf, dsnt, cf, cnt)

    # Also cross-check pure-Python verifier on all n=5,6 degree-sorted feasible graphs
    # and compare OracleBridge (release) + test_oracle_asan (ASan/UBSan) on batch graphs!
    oracle_rel = OracleBridge(BUILD_DIR / "liboracle189.dylib")
    batch_lines: List[str] = []
    batch_expected: List[Tuple[int, int, int, int, int, int]] = []  # is2, d1, d2, max_even, diam, trace

    total_sat_checks = 0
    for (n, D, s, md), (dsf, _dsnt, _cf, cnt) in sorted(bf_table.items()):
        # 1. Exact feasible count check (raw degree-sorted symmetry breaking, symmetric reach, T_max)
        r_enum = solve_single_task(
            n=n,
            D=D,
            slack=s,
            no_ej=True,
            min_diam=md,
            min_kappa=2,
            enumerate_feasible=True,
            use_lex_leader=False,
            use_chvatal=False,
        )
        assert r_enum["feasible_count"] == dsf, (
            f"Feasible count mismatch at n={n} D={D} s={s} min_diam={md}: "
            f"SAT={r_enum['feasible_count']} vs BF={dsf}"
        )

        # Feed n=5,6 (and s=0 or non-traceable on n=7) into batch oracle cross-check
        if (n <= 6 and s == 2 and md == 2) or (n == 7 and s == 0 and md == 2):
            for edges in r_enum.get("feasible_graphs", []):
                vr = verify_189.verify_graph(
                    n, edges=edges, slack=s, allow_diam2_for_testing=(md < 3)
                )
                masks = [0] * n
                for u, v in edges:
                    masks[u] |= 1 << v
                    masks[v] |= 1 << u

                is2_rel, _art, _ca = oracle_rel.check_2connected_cut(masks, n)
                ev_rel = oracle_rel.eval_even_excess(masks, n)
                paths_rel = oracle_rel.find_diverse_ham_paths(masks, n, max_paths=16)
                trace_rel = 1 if paths_rel else 0

                assert is2_rel == vr["two_connected"]
                assert ev_rel["d1"] == vr["d1"] and ev_rel["d2"] == vr["d2"]
                assert ev_rel["max_even"] == vr["max_dist_even"]
                assert ev_rel["diam"] == vr["diameter"]
                assert trace_rel == (1 if vr["traceable"] else 0)

                batch_lines.append(f"{n} " + " ".join(str(m) for m in masks))
                batch_expected.append(
                    (
                        1 if vr["two_connected"] else 0,
                        vr["d1"],
                        vr["d2"],
                        vr["max_dist_even"],
                        vr["diameter"],
                        1 if vr["traceable"] else 0,
                    )
                )

        # 2. Full CEGAR non-traceability check WITH Lex-Leader + Chvatal + BC-CE (both degree & star modes!)
        for mode_name in ("degree", "star"):
            r_cegar = solve_single_task(
                n=n,
                D=D,
                slack=s,
                no_ej=True,
                min_diam=md,
                min_kappa=2,
                enumerate_feasible=False,
                sb_mode=mode_name,
            )
            expected_sat = cnt > 0
            got_sat = r_cegar["status"] == "SAT"
            assert got_sat == expected_sat, (
                f"CEGAR ({mode_name}) SAT/UNSAT mismatch at n={n} D={D} s={s} min_diam={md}: "
                f"got {r_cegar['status']}, expected {'SAT' if expected_sat else 'UNSAT'} (cnt={cnt})"
            )
            total_sat_checks += 1

    # Verify Cut-Constrained SAT on K_{2,4} (n=6, D=2, C=2)
    r_cut_s0 = solve_single_task(n=6, D=2, slack=0, no_ej=True, min_diam=2, cut_size=2)
    assert r_cut_s0["status"] == "UNSAT"
    r_cut_s1 = solve_single_task(n=6, D=2, slack=1, no_ej=True, min_diam=2, cut_size=2)
    assert r_cut_s1["status"] == "SAT"
    assert r_cut_s1["witness"]["max_dist_even"] == 4

    # Batch-verify ASan/UBSan oracle against all collected graphs
    asan_bin = BUILD_DIR / "test_oracle_asan"
    p_asan = subprocess.run(
        [str(asan_bin), "--stdin-batch"],
        input="\n".join(batch_lines) + "\n",
        text=True,
        capture_output=True,
        check=False,
    )
    assert p_asan.returncode == 0, f"ASan batch check failed:\n{p_asan.stderr}"
    out_lines = [ln.strip() for ln in p_asan.stdout.strip().splitlines() if ln.strip()]
    assert len(out_lines) == len(batch_expected), (
        f"ASan batch output line mismatch: {len(out_lines)} vs {len(batch_expected)}"
    )
    for idx, (line, exp) in enumerate(zip(out_lines, batch_expected)):
        vals = [int(x) for x in line.split()]
        got = (vals[0], vals[3], vals[4], vals[5], vals[7], vals[8])
        assert got == exp, f"ASan vs verifier mismatch at graph {idx}: got={got}, exp={exp}"

    print(
        f"  [OK] Verified all {total_sat_checks} (n,D,s,min_diam) cases on n=5..7 "
        f"and {len(batch_expected)} graphs across Verifier + Release + ASan/UBSan"
    )


def gate3_positive_controls() -> None:
    print("\n=== Gate 3: Slack-Ladder Positive Control (n = 10, d_2 = 4, s = 1) ===")
    r_s0 = solve_single_task(n=10, D=4, slack=0, no_ej=True, min_diam=3)
    assert r_s0["status"] == "UNSAT", f"Expected n=10 D=4 s=0 UNSAT, got {r_s0['status']}"

    r_full = solve_single_task(n=10, D=4, slack=1)
    assert r_full["status"] == "SAT", f"Expected n=10 D=4 s=1 full CEGAR SAT, got {r_full['status']}"
    w_full = r_full["witness"]
    assert w_full["confirmed"] and w_full["d2"] == 4 and w_full["max_dist_even"] == 6
    assert w_full["diameter"] >= 3 and w_full["two_connected"] and w_full["non_traceable"]

    r_cut = solve_single_task(n=10, D=4, slack=1, cut_size=4)
    assert r_cut["status"] == "SAT", f"Expected n=10 D=4 C=4 s=1 SAT, got {r_cut['status']}"
    w_cut = r_cut["witness"]
    assert w_cut["confirmed"] and w_cut["d2"] == 4 and w_cut["max_dist_even"] == 6
    assert w_cut["diameter"] >= 3 and w_cut["two_connected"] and w_cut["non_traceable"]
    print(
        f"  [OK] Full CEGAR ({r_full['wall_sec']:.3f}s) and Cut-SAT C=4 ({r_cut['wall_sec']:.3f}s) "
        "both recovered verified n=10 d2=4 max_even=6 witnesses"
    )


def gate4_blocking_log_and_drat() -> None:
    print("\n=== Gate 4: Blocking-Log Replay Audit & DRAT Verification ===")
    with tempfile.TemporaryDirectory() as tmpd:
        tmp = Path(tmpd)
        cases = [(10, 3), (11, 2), (11, 3), (12, 4)]
        for n, D in cases:
            log_p = tmp / f"blog_n{n}_D{D}.jsonl"
            drat_p = tmp / f"proof_n{n}_D{D}.drat" if n <= 11 else None
            res = solve_single_task(
                n=n,
                D=D,
                slack=0,
                blocking_log_path=str(log_p),
                drat_path=str(drat_p) if drat_p else None,
            )
            assert res["status"] == "UNSAT", f"Expected UNSAT for n={n} D={D}, got {res['status']}"
            rep = verify_blocking_log(log_p)
            assert rep["valid"] is True
            drat_info = ""
            if drat_p is not None:
                assert drat_p.exists() and drat_p.stat().st_size > 0
                assert Path(str(drat_p) + ".cnf").exists()
                drat_info = f", DRAT {drat_p.stat().st_size}B"
            print(
                f"  [OK] n={n} D={D}: UNSAT ({res['wall_sec']:.3f}s), "
                f"replayed {rep['cuts_verified']} cuts + {rep['paths_verified']} paths{drat_info}"
            )


def gate5_asan_ubsan() -> None:
    print("\n=== Gate 5: ASan/UBSan Clean Execution ===")
    for cmd in (
        [str(BUILD_DIR / "test_oracle_asan")],
        [str(BUILD_DIR / "engine_dense_sample_asan"), "--self-test"],
        [
            str(BUILD_DIR / "engine_dense_sample_asan"),
            "--n",
            "16",
            "--slack",
            "0",
            "--threads",
            "2",
            "--steps",
            "300",
            "--time",
            "2.0",
        ],
    ):
        p = subprocess.run(cmd, cwd=str(REPO_ROOT), text=True, capture_output=True, check=False)
        assert p.returncode == 0, f"Command failed ({cmd}):\n{p.stdout}\n{p.stderr}"
        assert "AddressSanitizer" not in p.stderr and "UndefinedBehaviorSanitizer" not in p.stderr
        print(f"  [OK] {' '.join(Path(cmd[0]).name if i == 0 else x for i, x in enumerate(cmd))}")


def main() -> int:
    gate1_verifier_locked_and_selftest()
    gate2_bruteforce_soundness()
    gate3_positive_controls()
    gate4_blocking_log_and_drat()
    gate5_asan_ubsan()
    print("\n[ALL GATES 1-5 PASSED]")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
