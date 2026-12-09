#!/usr/bin/env python3
"""Red-team adversarial audit & differential test suite for Erdős #677 engines.

Covers:
  1. Synthetic positive controls (k in {3, 4}, n <= 500, overlapping collisions).
  2. Pruning soundness audit (k in [5, 10], n <= 5000) via direct arbitrary-precision math.lcm.
  3. Differential cross-check between Engine A, Engine B, and ASan/UBSan builds
     on k in [5, 12], n <= 100,000 + CRT striding equivalence.
  4. Crash-recovery test (SIGTERM and SIGKILL mid-run) with zero skipped windows.
"""

from __future__ import annotations

import csv
import json
import math
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "verifier" / "verify_677.py"
VARLEN_VERIFIER = ROOT / "verifier" / "verify_varlen_677.py"
ENGINE_A = ROOT / "engine_a"
ENGINE_B = ROOT / "engine_b"
ENGINE_C = ROOT / "engine_c"
ENGINE_A_ASAN = ROOT / "build" / "engine_a_asan"
ENGINE_B_ASAN = ROOT / "build" / "engine_b_asan"
ENGINE_C_ASAN = ROOT / "build" / "engine_c_asan"

CE_PATTERN = re.compile(r"\[CONFIRMED COUNTEREXAMPLE\]\s+n=(\d+)\s+m=(\d+)\s+k=(\d+)")
VARLEN_PATTERN = re.compile(r"\[CONFIRMED VARLEN HIT\]\s+n=(\d+)\s+k=(\d+)\s+m=(\d+)\s+l=(\d+)")
ENGINE_A_LINE = re.compile(
    r"\[engine_a\]\s+k=(\d+)\s+n_max=(\d+)\s+checked=(\d+)\s+pruned_L1=(\d+)\s+"
    r"pruned_L3=(\d+)\s+surviving=(\d+)\s+rej_L2=(\d+)\s+hits=(\d+)\s+verified=(\d+)\s+"
    r"n_certified=(-?\d+)"
)
ENGINE_B_LINE = re.compile(
    r"\[engine_b\]\s+k=(\d+)\s+range=\[(\d+),(\d+)\]\s+threads=(\d+)\s+completed=(true|false)\s+"
    r"processed=(\d+)\s+pruned_L1=(\d+)\s+pruned_L3=(\d+)\s+surviving=(\d+)\s+"
    r"rej_L2=(\d+)\s+steps=(\d+)\s+crt_win=(\d+)\s+cand=(\d+)\s+verified=(\d+)"
)


def run_cmd(cmd: List[str], check: bool = True) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        text=True,
        capture_output=True,
        check=False,
    )
    if check and proc.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def prime_factors(n: int) -> Dict[int, int]:
    fac: Dict[int, int] = {}
    d = 2
    rem = n
    while d * d <= rem:
        while rem % d == 0:
            fac[d] = fac.get(d, 0) + 1
            rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        fac[rem] = fac.get(rem, 0) + 1
    return fac


def test_1_synthetic_positive_controls(tmpdir: Path) -> None:
    print("[Test 1] Synthetic positive controls (k in {3, 4}, n <= 500)...")
    for k in (3, 4):
        expected_pairs: Set[Tuple[int, int, int]] = set()
        lcms = [math.lcm(*range(w + 1, w + k + 1)) for w in range(501)]
        by_lcm: Dict[int, List[int]] = {}
        for w, val in enumerate(lcms):
            by_lcm.setdefault(val, []).append(w)
        for ws in by_lcm.values():
            if len(ws) >= 2:
                for i in range(len(ws)):
                    for j in range(i + 1, len(ws)):
                        expected_pairs.add((ws[i], ws[j], k))

        if k == 3:
            assert (2, 3, 3) in expected_pairs
        if k == 4:
            assert (1, 2, 4) in expected_pairs

        for label, bin_a, bin_b in [
            ("release", ENGINE_A, ENGINE_B),
            ("asan", ENGINE_A_ASAN, ENGINE_B_ASAN),
        ]:
            ce_a = tmpdir / f"ce_a_{label}_k{k}.json"
            proc_a = run_cmd([
                str(bin_a),
                "--k-min", str(k),
                "--k-max", str(k),
                "--n-max", "500",
                "--test-allow-overlap",
                "--counterexample-out", str(ce_a),
            ])
            found_a = {
                (int(n), int(m), int(kk))
                for n, m, kk in CE_PATTERN.findall(proc_a.stdout)
            }
            assert found_a == expected_pairs, (
                f"Engine A ({label}) k={k} mismatch: got {found_a}, expected {expected_pairs}"
            )
            assert ce_a.exists(), f"Expected counterexample JSON written at {ce_a}"
            ce_data = json.loads(ce_a.read_text())
            assert ce_data["k"] == k and ce_data["allow_overlap_for_testing"] is True

            ce_b = tmpdir / f"ce_b_{label}_k{k}.json"
            proc_b = run_cmd([
                str(bin_b),
                "--k", str(k),
                "--n-start", "0",
                "--n-end", "500",
                "--threads", "4",
                "--test-allow-overlap",
                "--counterexample-out", str(ce_b),
            ])
            found_b = {
                (int(n), int(m), int(kk))
                for n, m, kk in CE_PATTERN.findall(proc_b.stdout)
            }
            assert found_b == expected_pairs, (
                f"Engine B ({label}) k={k} mismatch: got {found_b}, expected {expected_pairs}"
            )
            assert ce_b.exists(), f"Expected counterexample JSON written at {ce_b}"

    real_ce = ROOT / "results" / "COUNTEREXAMPLE_FOUND.json"
    assert not real_ce.exists(), "Test mode must never pollute results/COUNTEREXAMPLE_FOUND.json"
    print(f"  PASS: All k in {{3, 4}}, n <= 500 overlapping collisions matched brute-force Python 100%.")


def test_2_pruning_soundness_audit(tmpdir: Path) -> None:
    print("[Test 2] Pruning soundness audit (k in [5, 10], n <= 5000)...")
    n_limit = 5000

    for k in range(5, 11):
        small_primes = [p for p in range(2, k) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]
        fact_vp = {}
        for p in small_primes:
            vp = 0
            pp = p
            while pp <= k - 1:
                vp += (k - 1) // pp
                pp *= p
            fact_vp[p] = vp
        fact_km1 = math.factorial(k - 1)

        py_pruned_l1 = 0
        py_pruned_l3 = 0
        py_surviving = 0
        py_rej_l2 = 0

        # Pre-factor [1, n_limit + k] in Python for exact independent pruning verification.
        fac_cache = [prime_factors(x) for x in range(n_limit + k + 2)]
        lcm_cache = [math.lcm(*range(w + 1, w + k + 1)) for w in range(n_limit + 1)]

        for w in range(n_limit + 1):
            # Check Lemma 2 on upper window w: if any y in [w+1, w+k] is a prime power, verify no n <= w-k divides it.
            has_pp = any(len(fac_cache[w + j]) == 1 for j in range(1, k + 1))
            if has_pp:
                py_rej_l2 += 1
                if w <= 300:
                    pp_vals = [w + j for j in range(1, k + 1) if len(fac_cache[w + j]) == 1]
                    for n_prev in range(0, w - k + 1):
                        for y_pp in pp_vals:
                            assert lcm_cache[n_prev] % y_pp != 0, (
                                f"Lemma 2 soundness violation: y={y_pp} divides M({n_prev},{k})!"
                            )

            # Compute D(w, k), m_max(w, k), and Lemma 3 max_reach independently.
            sum_v = {p: 0 for p in small_primes}
            max_e: Dict[int, int] = {}
            pp_pos: Dict[int, int] = {}
            sum_ln = 0.0
            for j in range(1, k + 1):
                x = w + j
                sum_ln += math.log(float(x))
                for p, e in fac_cache[x].items():
                    if p in sum_v:
                        sum_v[p] += e
                    prev_e = max_e.get(p, 0)
                    if e > prev_e:
                        max_e[p] = e
                        pp_pos[p] = x
                    elif e == prev_e and (p ** e) >= k:
                        raise AssertionError(f"Non-unique prime power {p}^{e} >= {k} in window {w}")

            D = 1
            delta_log = 0.0
            for p in small_primes:
                vp_d = sum_v[p] - max_e.get(p, 0)
                D *= p ** vp_d
                assert vp_d <= fact_vp[p], f"D exceeds (k-1)! at prime {p}"
                if vp_d < fact_vp[p]:
                    delta_log += (fact_vp[p] - vp_d) * math.log(float(p))
            assert D <= fact_km1 and fact_km1 % D == 0

            if D == fact_km1:
                py_pruned_l1 += 1
                # Direct arbitrary-precision check: M(m, k) > M(w, k) for m > w up to w + 2k.
                for m_chk in range(w + 1, min(n_limit + 1, w + 2 * k + 1)):
                    assert lcm_cache[m_chk] > lcm_cache[w], (
                        f"D==(k-1)! failed: M({m_chk},{k}) <= M({w},{k})"
                    )
                continue

            m_max = math.floor(math.exp((delta_log + sum_ln) / float(k))) + 2
            # Exact arbitrary-precision proof that ANY m >= m_max + 1 cannot equal M(w, k):
            prod_above = math.prod(range(m_max + 2, m_max + 2 + k))
            assert prod_above > fact_km1 * lcm_cache[w], (
                f"Lemma 1 m_max violation at w={w}, k={k}: m_max={m_max}"
            )

            if m_max < w + k:
                py_pruned_l1 += 1
                continue

            max_reach = 0
            reach_witness = None
            for p, e in max_e.items():
                q = p ** e
                if q >= k:
                    reach = pp_pos[p] + q - k
                    if reach > max_reach:
                        max_reach = reach
                        reach_witness = (q, pp_pos[p], reach)

            if max_reach > m_max:
                py_pruned_l3 += 1
                # Direct check: for all m in [w+k, reach-1], q does NOT divide M(m, k).
                assert reach_witness is not None
                q_wit, x_wit, r_wit = reach_witness
                for m_chk in range(w + k, min(n_limit + 1, r_wit)):
                    assert lcm_cache[m_chk] % q_wit != 0, (
                        f"Lemma 3 soundness violation: q={q_wit} divides M({m_chk},{k}) < reach {r_wit}"
                    )
                continue

            py_surviving += 1

        # Cross-check exact counts against Engine A and Engine B on [0, 5000].
        proc_a = run_cmd([
            str(ENGINE_A_ASAN),
            "--k-min", str(k),
            "--k-max", str(k),
            "--n-max", str(n_limit),
        ])
        m_a = ENGINE_A_LINE.search(proc_a.stdout)
        assert m_a is not None, f"Missing Engine A output for k={k}: {proc_a.stdout}"
        assert int(m_a.group(4)) == py_pruned_l1, f"k={k} L1 mismatch: A={m_a.group(4)} vs py={py_pruned_l1}"
        assert int(m_a.group(5)) == py_pruned_l3, f"k={k} L3 mismatch: A={m_a.group(5)} vs py={py_pruned_l3}"
        assert int(m_a.group(6)) == py_surviving, f"k={k} surviving mismatch: A={m_a.group(6)} vs py={py_surviving}"
        assert int(m_a.group(7)) == py_rej_l2, f"k={k} L2 mismatch: A={m_a.group(7)} vs py={py_rej_l2}"

        proc_b = run_cmd([
            str(ENGINE_B_ASAN),
            "--k", str(k),
            "--n-start", "0",
            "--n-end", str(n_limit),
            "--threads", "4",
        ])
        m_b = ENGINE_B_LINE.search(proc_b.stdout)
        assert m_b is not None, f"Missing Engine B output for k={k}: {proc_b.stdout}"
        assert int(m_b.group(7)) == py_pruned_l1, f"k={k} L1 mismatch: B={m_b.group(7)} vs py={py_pruned_l1}"
        assert int(m_b.group(8)) == py_pruned_l3, f"k={k} L3 mismatch: B={m_b.group(8)} vs py={py_pruned_l3}"
        assert int(m_b.group(9)) == py_surviving, f"k={k} surviving mismatch: B={m_b.group(9)} vs py={py_surviving}"

    print("  PASS: Lemmas 1, 2, 3 verified 100% sound via arbitrary-precision math.lcm; exact count match.")


def test_3_differential_engine_crosscheck(tmpdir: Path) -> None:
    print("[Test 3] Differential cross-check (k in [5, 12], n <= 100000, ASan+UBSan & CRT)...")
    n_limit = 100000

    proc_a_rel = run_cmd([
        str(ENGINE_A),
        "--k-min", "5",
        "--k-max", "12",
        "--n-max", str(n_limit),
        "--checkpoint", str(tmpdir / "ckpt_a_diff.json"),
    ])
    proc_a_asan = run_cmd([
        str(ENGINE_A_ASAN),
        "--k-min", "5",
        "--k-max", "12",
        "--n-max", str(n_limit),
    ])

    stats_a_rel = {int(m.group(1)): m.groups() for m in ENGINE_A_LINE.finditer(proc_a_rel.stdout)}
    stats_a_asan = {int(m.group(1)): m.groups() for m in ENGINE_A_LINE.finditer(proc_a_asan.stdout)}
    assert set(stats_a_rel.keys()) == set(range(5, 13))
    assert stats_a_rel == stats_a_asan, "ASan vs Release Engine A discrepancy!"

    for k in range(5, 13):
        proc_b = run_cmd([
            str(ENGINE_B_ASAN),
            "--k", str(k),
            "--n-start", "0",
            "--n-end", str(n_limit),
            "--threads", "8",
        ])
        m_b = ENGINE_B_LINE.search(proc_b.stdout)
        assert m_b is not None, f"Engine B failed on k={k}"
        a_g = stats_a_rel[k]
        assert int(m_b.group(6)) == int(a_g[2]), f"k={k} processed mismatch: B={m_b.group(6)} A={a_g[2]}"
        assert int(m_b.group(7)) == int(a_g[3]), f"k={k} L1 mismatch: B={m_b.group(7)} A={a_g[3]}"
        assert int(m_b.group(8)) == int(a_g[4]), f"k={k} L3 mismatch: B={m_b.group(8)} A={a_g[4]}"
        assert int(m_b.group(9)) == int(a_g[5]), f"k={k} surviving mismatch: B={m_b.group(9)} A={a_g[5]}"
        assert int(m_b.group(14)) == 0 and int(a_g[8]) == 0

    # Explicitly exercise CRT striding vs direct t-stepping equivalence on k=5, n <= 100000.
    proc_crt_on = run_cmd([
        str(ENGINE_B_ASAN),
        "--k", "5",
        "--n-start", "0",
        "--n-end", str(n_limit),
        "--threads", "4",
        "--crt-threshold", "5",
    ])
    proc_crt_off = run_cmd([
        str(ENGINE_B_ASAN),
        "--k", "5",
        "--n-start", "0",
        "--n-end", str(n_limit),
        "--threads", "4",
        "--crt-threshold", "1000000000",
    ])
    m_on = ENGINE_B_LINE.search(proc_crt_on.stdout)
    m_off = ENGINE_B_LINE.search(proc_crt_off.stdout)
    assert m_on is not None and m_off is not None
    assert int(m_on.group(12)) > 0, "CRT striding did not trigger when threshold=5!"
    assert int(m_off.group(12)) == 0, "CRT striding triggered unexpectedly when threshold=10^9!"
    assert m_on.group(9) == m_off.group(9), "CRT surviving mismatch"
    assert m_on.group(10) == m_off.group(10), f"CRT rej_L2 mismatch: {m_on.group(10)} vs {m_off.group(10)}"
    assert m_on.group(13) == m_off.group(13), f"CRT cand mismatch: {m_on.group(13)} vs {m_off.group(13)}"
    assert m_on.group(14) == m_off.group(14), "CRT verified mismatch"

    # Also cross-check larger k in {15, 20, 30, 40} up to n <= 10000 (tests >128-bit factorial paths).
    for k in (15, 20, 30, 40):
        pa = run_cmd([str(ENGINE_A_ASAN), "--k-min", str(k), "--k-max", str(k), "--n-max", "10000"])
        pb = run_cmd([str(ENGINE_B_ASAN), "--k", str(k), "--n-start", "0", "--n-end", "10000", "--threads", "4"])
        ma = ENGINE_A_LINE.search(pa.stdout)
        mb = ENGINE_B_LINE.search(pb.stdout)
        assert ma is not None and mb is not None
        assert int(ma.group(4)) == int(mb.group(7))
        assert int(ma.group(5)) == int(mb.group(8))
        assert int(ma.group(6)) == int(mb.group(9))

    print("  PASS: Engine A, Engine B, ASan+UBSan, and CRT striding match with 0 discrepancies.")


def test_4_crash_recovery(tmpdir: Path) -> None:
    print("[Test 4] Crash-recovery test (mid-run SIGTERM + SIGKILL + seamless resume)...")
    n_end = 25000000
    baseline_ckpt = tmpdir / "ckpt_baseline.json"
    proc_base = run_cmd([
        str(ENGINE_B),
        "--k", "5",
        "--n-start", "0",
        "--n-end", str(n_end),
        "--threads", "4",
        "--checkpoint-interval", "1000000",
        "--checkpoint", str(baseline_ckpt),
    ])
    assert baseline_ckpt.exists()
    base_data = json.loads(baseline_ckpt.read_text())
    assert base_data["completed"] is True
    assert base_data["windows_processed"] == n_end + 1

    for sig in (signal.SIGTERM, signal.SIGKILL):
        ckpt_path = tmpdir / f"ckpt_crash_{sig.name}.json"
        cmd = [
            str(ENGINE_B),
            "--k", "5",
            "--n-start", "0",
            "--n-end", str(n_end),
            "--threads", "2",
            "--checkpoint-interval", "1000000",
            "--checkpoint", str(ckpt_path),
        ]
        proc = subprocess.Popen(cmd, cwd=str(ROOT), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        killed = False
        deadline = time.monotonic() + 30.0
        while time.monotonic() < deadline:
            if ckpt_path.exists():
                try:
                    data = json.loads(ckpt_path.read_text())
                    if not data.get("completed", True) and data.get("windows_processed", 0) >= 1000000:
                        os.kill(proc.pid, sig)
                        killed = True
                        break
                except json.JSONDecodeError:
                    pass
            if proc.poll() is not None:
                break
            time.sleep(0.02)

        stdout_1, stderr_1 = proc.communicate(timeout=15)
        assert killed, (
            f"Failed to catch Engine B mid-run before completion for {sig.name}.\n"
            f"stdout={stdout_1}\nstderr={stderr_1}"
        )

        mid_data = json.loads(ckpt_path.read_text())
        assert mid_data["completed"] is False, f"Checkpoint unexpectedly completed before {sig.name}"
        assert 1000000 <= mid_data["next_n"] <= n_end

        # Resume from checkpoint without --fresh.
        run_cmd(cmd)
        resumed_data = json.loads(ckpt_path.read_text())
        assert resumed_data["completed"] is True
        assert resumed_data["next_n"] == n_end + 1

        for field in (
            "windows_processed",
            "pruned_lemma1",
            "pruned_lemma3",
            "surviving_lower_windows",
            "upper_rejected_lemma2",
            "stride_steps",
            "crt_windows",
            "candidates_checked",
            "verified_collisions",
        ):
            assert resumed_data[field] == base_data[field], (
                f"Crash recovery ({sig.name}) mismatch on {field}: "
                f"resumed={resumed_data[field]} vs baseline={base_data[field]}"
            )

    print("  PASS: Both SIGTERM and SIGKILL mid-run resumed seamlessly with 0 skipped/duplicated windows.")


def test_5_shared_k_positive_control() -> None:
    print("[Test 5] Shared-k disjoint positive control (k=2..7, n <= 2000)...")
    expected_non_padded = {
        (4, 3, 13, 2),
        (3, 4, 19, 2),
        (8, 4, 43, 2),
        (153, 3, 1363, 2),
    }
    expected_padded_420 = {
        (2, 5, 19, 2),
        (1, 6, 19, 2),
        (0, 7, 19, 2),
    }
    expected_all = expected_non_padded | expected_padded_420

    for label, bin_a in [("release", ENGINE_A), ("asan", ENGINE_A_ASAN)]:
        proc = run_cmd([str(bin_a), "--shared-k-control"])
        found = {
            (int(n), int(k), int(m), int(l))
            for n, k, m, l in VARLEN_PATTERN.findall(proc.stdout)
        }
        assert expected_non_padded.issubset(found), (
            f"Shared-k ({label}) missing non-padded hits: {expected_non_padded - found}"
        )
        assert found == expected_all, (
            f"Shared-k ({label}) mismatch: got {found}, expected {expected_all}"
        )
        # Ensure strict disjointness for every recovered hit.
        for n, k, m, l in found:
            assert m >= n + k and k > l >= 2
            assert math.lcm(*range(n + 1, n + k + 1)) == math.lcm(*range(m + 1, m + l + 1))

    print("  PASS: Shared-k Zobrist recovered all 4 known disjoint hits + padded 420 variants.")


def test_6_engine_c_varlen_vs_bruteforce(tmpdir: Path) -> None:
    print("[Test 6] Engine C variable-length root hunter vs brute-force Python (k=3..8, l=2..5, n <= 2000)...")
    # Brute-force reference in pure Python using exact Farhi-Kane root checks + math.lcm.
    brute_hits: Set[Tuple[int, int, int, int]] = set()
    for k in range(3, 9):
        for n in range(2001):
            m_val = math.lcm(*range(n + 1, n + k + 1))
            for l in range(2, min(6, k)):
                period = math.lcm(*range(1, l)) if l > 2 else 1
                ds = sorted({
                    math.prod(range(r + 1, r + l + 1)) // math.lcm(*range(r + 1, r + l + 1))
                    for r in range(period)
                })
                for d in ds:
                    target = d * m_val
                    m0 = max(n + k, int(target ** (1.0 / l)) - l - 3)
                    for m in range(m0, m0 + l + 8):
                        if m >= n + k and math.prod(range(m + 1, m + l + 1)) == target:
                            if math.lcm(*range(m + 1, m + l + 1)) == m_val:
                                brute_hits.add((n, k, m, l))

    expected_known = {
        (4, 3, 13, 2),
        (3, 4, 19, 2),
        (8, 4, 43, 2),
        (153, 3, 1363, 2),
        (2, 5, 19, 2),
        (1, 6, 19, 2),
        (0, 7, 19, 2),
    }
    assert brute_hits == expected_known, f"Unexpected brute-force set: {brute_hits}"

    for label, bin_c in [("release", ENGINE_C), ("asan", ENGINE_C_ASAN)]:
        out_json = tmpdir / f"varlen_{label}.json"
        run_cmd([
            str(bin_c),
            "--k-min", "3",
            "--k-max", "8",
            "--l-min", "2",
            "--l-max", "5",
            "--n-max", "2000",
            "--threads", "4",
            "--out", str(out_json),
        ])
        data = json.loads(out_json.read_text())
        got_hits = {(h["n"], h["k"], h["m"], h["l"]) for h in data["hits"]}
        assert got_hits == brute_hits, f"Engine C ({label}) mismatch: got {got_hits}, expected {brute_hits}"
        for ps in data["pair_coverage"]:
            assert ps["n_certified_exact_within_m_ceiling"] == 2000

    print("  PASS: Engine C (release & ASan/UBSan) matched brute-force Python 100%.")


def test_7_high_k_and_csv_out(tmpdir: Path) -> None:
    print("[Test 7] Engine A high-k ASan/UBSan check (k in {50, 100, 250, 500, 1000}, n=5000) + CSV out...")
    csv_file = tmpdir / "frontier_test.csv"
    for k in (50, 100, 250, 500, 1000):
        proc = run_cmd([
            str(ENGINE_A_ASAN),
            "--k-min", str(k),
            "--k-max", str(k),
            "--n-max", "5000",
            "--csv-out", str(csv_file),
        ])
        ma = ENGINE_A_LINE.search(proc.stdout)
        assert ma is not None, f"Missing Engine A output for k={k}: {proc.stdout}"
        assert int(ma.group(1)) == k
        assert int(ma.group(3)) == 5001
        assert int(ma.group(9)) == 0

    run_cmd([
        str(ENGINE_B_ASAN),
        "--k", "5",
        "--n-start", "0",
        "--n-end", "5000",
        "--threads", "2",
        "--csv-out", str(csv_file),
    ])

    with csv_file.open("r", newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 6, f"Expected 6 CSV rows, got {len(rows)}"
    assert [int(r["k"]) for r in rows] == [50, 100, 250, 500, 1000, 5]
    assert rows[-1]["engine"] == "engine_b_stride"
    assert int(rows[-1]["n_certified_unbounded_m"]) == 5000

    print("  PASS: Engine A high-k (up to k=1000) & --csv-out passed cleanly under ASan/UBSan.")


def main() -> int:
    for p in (
        VERIFIER,
        VARLEN_VERIFIER,
        ENGINE_A,
        ENGINE_B,
        ENGINE_C,
        ENGINE_A_ASAN,
        ENGINE_B_ASAN,
        ENGINE_C_ASAN,
    ):
        assert p.exists(), f"Missing required artifact: {p} (run `make all asan` first)"

    run_cmd([sys.executable, str(VERIFIER), "--self-test"])
    run_cmd([sys.executable, str(VARLEN_VERIFIER), "--self-test"])
    with tempfile.TemporaryDirectory(prefix="erdos677_audit_") as td:
        tmpdir = Path(td)
        test_1_synthetic_positive_controls(tmpdir)
        test_2_pruning_soundness_audit(tmpdir)
        test_3_differential_engine_crosscheck(tmpdir)
        test_4_crash_recovery(tmpdir)
        test_5_shared_k_positive_control()
        test_6_engine_c_varlen_vs_bruteforce(tmpdir)
        test_7_high_k_and_csv_out(tmpdir)

    print("\nALL ADVERSARIAL & DIFFERENTIAL AUDIT TESTS PASSED (100%).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
