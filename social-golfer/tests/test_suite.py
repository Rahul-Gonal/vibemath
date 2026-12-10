#!/usr/bin/env python3
"""Comprehensive test suite for Social Golfer (35, 4^5 5^3) solver stack."""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "verifier"))

import sgp_sat_finisher  # noqa: E402
import sgp_z7_search  # noqa: E402
import verify_sgp  # noqa: E402


class TestSocialGolferSuite(unittest.TestCase):
    def test_1_verifier_self_test_and_permissions(self) -> None:
        verifier = ROOT / "verifier" / "verify_sgp.py"
        mode = stat.S_IMODE(verifier.stat().st_mode)
        self.assertEqual(
            mode,
            0o444,
            f"Verifier permissions should be 0444, got {oct(mode)}",
        )
        proc = subprocess.run(
            [sys.executable, str(verifier), "--self-test"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("ALL VERIFIER SELF-TESTS PASSED", proc.stdout)

    def test_2_asan_ubsan_r8_and_r9(self) -> None:
        asan_bin = ROOT / "build" / "sgp_search_asan"
        self.assertTrue(asan_bin.exists(), "build/sgp_search_asan missing")

        proc_r8 = subprocess.run(
            [
                str(asan_bin),
                "--rounds",
                "8",
                "--threads",
                "2",
                "--time",
                "5",
                "--verify-invariants",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_r8.returncode, 0, proc_r8.stdout + proc_r8.stderr)
        combined = proc_r8.stdout + proc_r8.stderr
        self.assertNotIn("AddressSanitizer", combined)
        self.assertNotIn("UndefinedBehaviorSanitizer", combined)
        self.assertNotIn("ERROR", combined)
        self.assertIn("SUMMARY rounds=8", proc_r8.stdout)

        proc_r8_gen = subprocess.run(
            [
                str(asan_bin),
                "--rounds",
                "8",
                "--threads",
                "2",
                "--time",
                "2",
                "--no-z8",
                "--verify-invariants",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_r8_gen.returncode, 0, proc_r8_gen.stdout + proc_r8_gen.stderr)
        combined_gen = proc_r8_gen.stdout + proc_r8_gen.stderr
        self.assertNotIn("AddressSanitizer", combined_gen)
        self.assertNotIn("UndefinedBehaviorSanitizer", combined_gen)
        self.assertNotIn("ERROR", combined_gen)

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            pref_path = td_path / "prefixes_asan.jsonl"
            out_path = td_path / "best_r9_asan.json"
            proc_r9 = subprocess.run(
                [
                    str(asan_bin),
                    "--rounds",
                    "9",
                    "--threads",
                    "2",
                    "--time",
                    "2",
                    "--verify-invariants",
                    "--out",
                    str(out_path),
                    "--export-prefixes",
                    str(pref_path),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_r9.returncode, 0, proc_r9.stdout + proc_r9.stderr)
            combined9 = proc_r9.stdout + proc_r9.stderr
            self.assertNotIn("AddressSanitizer", combined9)
            self.assertNotIn("UndefinedBehaviorSanitizer", combined9)
            self.assertNotIn("ERROR", combined9)
            self.assertTrue(out_path.exists())
            raw_best = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(len(raw_best), 9)
            coll_best, _, _ = sgp_sat_finisher.evaluate_schedule(raw_best)
            self.assertGreaterEqual(coll_best, 0)

            self.assertTrue(pref_path.exists())
            lines = [ln for ln in pref_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertGreaterEqual(len(lines), 1)
            self.assertLessEqual(len(lines), 2000)
            seen_hashes: set[str] = set()
            for ln in lines[:10]:
                rec = json.loads(ln)
                self.assertIn(rec["k"], (6, 7, 8))
                self.assertNotIn(rec["hash"], seen_hashes)
                seen_hashes.add(rec["hash"])
                ok, msg, _, _, _ = sgp_sat_finisher.analyze_prefix(
                    rec["rounds"], target_rounds=9, max_five_cap=7
                )
                self.assertTrue(ok, msg)

    def test_3_mandatory_r8_positive_control(self) -> None:
        bin_path = ROOT / "build" / "sgp_search"
        self.assertTrue(bin_path.exists(), "build/sgp_search missing")

        proc = subprocess.run(
            [str(bin_path), "--rounds", "8", "--threads", "8", "--time", "30"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("zero_hit=true", proc.stdout, proc.stdout + proc.stderr)

        best_r8 = ROOT / "results" / "BEST_SCHEDULE_R8.json"
        self.assertTrue(best_r8.exists(), "results/BEST_SCHEDULE_R8.json not created")

        vproc = subprocess.run(
            [
                sys.executable,
                str(ROOT / "verifier" / "verify_sgp.py"),
                str(best_r8),
                "--expected-rounds",
                "8",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(vproc.returncode, 0, vproc.stdout + vproc.stderr)
        self.assertIn("pairs_covered=480/595", vproc.stdout)

    def test_4_sat_finisher_r8_prefix_control_and_unit_tests(self) -> None:
        # Unit test A: extend 2-round schedule to 3 rounds with max_five_cap=2
        base2 = verify_sgp._build_valid_two_round_schedule()
        status, sched3, _ = sgp_sat_finisher.solve_prefix_sat(
            base2, target_rounds=3, timeout_sec=10.0, max_five_cap=2
        )
        self.assertEqual(status, "SAT")
        assert sched3 is not None
        ok, msg, stats = verify_sgp.verify_schedule_data(sched3, expected_rounds=3)
        self.assertTrue(ok, msg)
        self.assertLessEqual(stats["max_five_groups"], 2)

        # Unit test B: infeasible b_g cap is immediately proven UNSAT
        status_unsat, _, _ = sgp_sat_finisher.solve_prefix_sat(
            base2, target_rounds=9, timeout_sec=5.0, max_five_cap=1
        )
        self.assertEqual(status_unsat, "UNSAT")

        # Positive Control: complete first 6 rounds of BEST_SCHEDULE_R8.json -> R=8
        best_r8 = ROOT / "results" / "BEST_SCHEDULE_R8.json"
        if not best_r8.exists():
            self.test_3_mandatory_r8_positive_control()
        r8_data = json.loads(best_r8.read_text(encoding="utf-8"))
        prefix6 = r8_data[:6]

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            pref6_path = td_path / "prefix6.json"
            pref6_path.write_text(json.dumps(prefix6), encoding="utf-8")
            out_sat = td_path / "sat_r8.json"

            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "src" / "sgp_sat_finisher.py"),
                    "--prefix",
                    str(pref6_path),
                    "--target-rounds",
                    "8",
                    "--timeout-per-prefix",
                    "20",
                    "--out",
                    str(out_sat),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("status=SAT", proc.stdout, proc.stdout + proc.stderr)
            self.assertTrue(out_sat.exists())

            vproc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "verifier" / "verify_sgp.py"),
                    str(out_sat),
                    "--expected-rounds",
                    "8",
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(vproc.returncode, 0, vproc.stdout + vproc.stderr)

            # Batch JSONL test with 1 invalid (colliding) prefix and 1 valid k=6 prefix
            bad_prefix = [list(list(g) for g in r8_data[0]), list(list(g) for g in r8_data[0])]
            batch_jsonl = td_path / "batch.jsonl"
            batch_jsonl.write_text(
                json.dumps({"k": 2, "rounds": bad_prefix, "hash": "bad"}) + "\n"
                + json.dumps({"k": 6, "rounds": prefix6, "hash": "good6"}) + "\n",
                encoding="utf-8",
            )
            batch_out = td_path / "batch_sat_r8.json"
            bproc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "src" / "sgp_sat_finisher.py"),
                    "--prefixes",
                    str(batch_jsonl),
                    "--target-rounds",
                    "8",
                    "--workers",
                    "2",
                    "--timeout-per-prefix",
                    "20",
                    "--out",
                    str(batch_out),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(bproc.returncode, 0, bproc.stdout + bproc.stderr)
            self.assertIn("sat=1", bproc.stdout, bproc.stdout + bproc.stderr)
            self.assertTrue(batch_out.exists())

    def test_5_z7_base_generator_unit_tests(self) -> None:
        gen = sgp_z7_search.Z7BaseGenerator(seed=123)
        try:
            seen_keys: set[tuple[int, ...]] = set()
            for _ in range(5):
                item = gen.next_unique_base()
                self.assertIsNotNone(item)
                assert item is not None
                base_round, rounds7, key = item
                self.assertEqual(len(base_round), 8)
                self.assertNotIn(key, seen_keys)
                seen_keys.add(key)
                ok, reason = sgp_z7_search.verify_z7_prefix(rounds7)
                self.assertTrue(ok, reason)
                self.assertEqual(len(sgp_z7_search.base_used_classes(base_round)), 60)
        finally:
            gen.close()

    def test_6_lns_unit_and_cli_repair(self) -> None:
        best_r8 = ROOT / "results" / "BEST_SCHEDULE_R8.json"
        if not best_r8.exists():
            self.test_3_mandatory_r8_positive_control()
        r8_data = json.loads(best_r8.read_text(encoding="utf-8"))

        # Corrupt round 7 by copying groups from round 0 into round 7
        corrupted = [list(list(g) for g in rnd) for rnd in r8_data]
        corrupted[7] = [list(g) for g in corrupted[0]]
        coll0, _, _ = sgp_sat_finisher.evaluate_schedule(corrupted)
        self.assertGreater(coll0, 0)

        status, repaired, new_coll = sgp_sat_finisher._solve_lns_neighborhood(
            corrupted, drop_indices=[6, 7], timeout_sec=10.0, max_five_cap=8
        )
        self.assertEqual(status, "IMPROVED")
        self.assertEqual(new_coll, 0)
        assert repaired is not None
        ok, msg, _ = verify_sgp.verify_schedule_data(repaired, expected_rounds=8)
        self.assertTrue(ok, msg)

        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            in_path = td_path / "corrupted_r8.json"
            out_path = td_path / "repaired_r8.json"
            in_path.write_text(json.dumps(corrupted), encoding="utf-8")

            proc = subprocess.run(
                [
                    sys.executable,
                    str(ROOT / "src" / "sgp_sat_finisher.py"),
                    "--lns",
                    str(in_path),
                    "--lns-rounds",
                    "3",
                    "--lns-timeout",
                    "5",
                    "--out",
                    str(out_path),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            self.assertIn("zero_hit=true", proc.stdout, proc.stdout + proc.stderr)
            self.assertTrue(out_path.exists())
            ok2, msg2, _ = verify_sgp.verify_schedule_data(
                json.loads(out_path.read_text(encoding="utf-8")), expected_rounds=8
            )
            self.assertTrue(ok2, msg2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
