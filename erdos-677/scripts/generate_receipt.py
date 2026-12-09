#!/usr/bin/env python3
"""Consolidate Erdős #677 frontier checkpoints and emit cryptographic SHA-256 RECEIPT.json.

Pure Python 3 standard library only.
"""

from __future__ import annotations

import csv
import datetime as dt
import hashlib
import json
import math
import os
import platform
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
SRC_DIR = ROOT / "src"

CSV_FIELDNAMES = [
    "engine",
    "k",
    "n_start",
    "n_end",
    "n_certified_unbounded_m",
    "windows_checked",
    "pruned_lemma1",
    "pruned_lemma3",
    "pruned_l1_l3_pct",
    "surviving_lower_windows",
    "surviving_rate_pct",
    "upper_rejected_lemma2",
    "rej_l2_pct",
    "candidates_or_hits",
    "verified_collisions",
    "elapsed_sec",
    "throughput_win_per_sec",
    "max_rss_bytes",
    "checkpoint_file",
]


def sha256_file(path: Path) -> Optional[str]:
    if not path.is_file():
        return None
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def run_capture(cmd: List[str]) -> str:
    try:
        proc = subprocess.run(cmd, cwd=str(ROOT), text=True, capture_output=True, check=False)
        if proc.returncode == 0:
            return proc.stdout.strip()
    except OSError:
        pass
    return ""


def _record_from_engine_a_entry(r: Dict[str, Any], rel_ckpt: str) -> Dict[str, Any]:
    checked = int(r["windows_checked"])
    l1 = int(r["pruned_lemma1"])
    l3 = int(r["pruned_lemma3"])
    surv = int(r["surviving_lower_windows"])
    l2 = int(r["upper_rejected_lemma2"])
    hits = int(r["hash_hits"])
    ver = int(r["verified_collisions"])
    el = float(r["elapsed_sec"])
    return {
        "engine": "engine_a_zobrist",
        "k": int(r["k"]),
        "n_start": 0,
        "n_end": int(r["n_max"]),
        "n_certified_unbounded_m": int(r["n_certified_unbounded_m"]),
        "windows_checked": checked,
        "pruned_lemma1": l1,
        "pruned_lemma3": l3,
        "pruned_l1_l3_pct": f"{(100.0 * (l1 + l3) / checked) if checked > 0 else 0.0:.4f}",
        "surviving_lower_windows": surv,
        "surviving_rate_pct": f"{(100.0 * surv / checked) if checked > 0 else 0.0:.4f}",
        "upper_rejected_lemma2": l2,
        "rej_l2_pct": f"{(100.0 * l2 / checked) if checked > 0 else 0.0:.4f}",
        "candidates_or_hits": hits,
        "verified_collisions": ver,
        "elapsed_sec": f"{el:.6f}",
        "throughput_win_per_sec": f"{(checked / el) if el > 0 else 0.0:.1f}",
        "max_rss_bytes": int(r.get("max_rss_bytes", 0)),
        "checkpoint_file": rel_ckpt,
    }


def _record_from_engine_b(data: Dict[str, Any], rel_ckpt: str) -> Dict[str, Any]:
    checked = int(data["windows_processed"])
    l1 = int(data["pruned_lemma1"])
    l3 = int(data["pruned_lemma3"])
    surv = int(data["surviving_lower_windows"])
    l2 = int(data["upper_rejected_lemma2"])
    cand = int(data["candidates_checked"])
    ver = int(data["verified_collisions"])
    el = float(data["elapsed_sec"])
    n_start = int(data["n_start"])
    n_end = int(data["n_end"])
    n_cert = n_end if (n_start == 0 and data.get("completed", False)) else -1
    return {
        "engine": "engine_b_stride",
        "k": int(data["k"]),
        "n_start": n_start,
        "n_end": n_end,
        "n_certified_unbounded_m": n_cert,
        "windows_checked": checked,
        "pruned_lemma1": l1,
        "pruned_lemma3": l3,
        "pruned_l1_l3_pct": f"{(100.0 * (l1 + l3) / checked) if checked > 0 else 0.0:.4f}",
        "surviving_lower_windows": surv,
        "surviving_rate_pct": f"{(100.0 * surv / checked) if checked > 0 else 0.0:.4f}",
        "upper_rejected_lemma2": l2,
        "rej_l2_pct": f"{(100.0 * l2 / cand) if cand > 0 else 0.0:.4f}",
        "candidates_or_hits": cand,
        "verified_collisions": ver,
        "elapsed_sec": f"{el:.6f}",
        "throughput_win_per_sec": f"{(checked / el) if el > 0 else 0.0:.1f}",
        "max_rss_bytes": int(data.get("max_rss_bytes", 0)),
        "checkpoint_file": rel_ckpt,
    }


def consolidate_frontiers() -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], List[str]]:
    contiguous_by_k: Dict[int, List[Dict[str, Any]]] = {}
    probe_slices: List[Dict[str, Any]] = []
    parsed_files: List[str] = []

    json_paths = sorted(
        set(RESULTS.glob("ckpt_*.json"))
        | set(RESULTS.glob("checkpoint_*.json"))
        | set(RESULTS.glob("probe_*.json"))
    )

    for jp in json_paths:
        try:
            data = json.loads(jp.read_text())
        except (OSError, json.JSONDecodeError):
            continue
        if data.get("test_allow_overlap", False):
            continue
        rel = str(jp.relative_to(ROOT))
        engine = data.get("engine", "")
        if engine == "engine_a_zobrist":
            parsed_files.append(rel)
            for entry in data.get("results", []):
                rec = _record_from_engine_a_entry(entry, rel)
                contiguous_by_k.setdefault(rec["k"], []).append(rec)
        elif engine == "engine_b_stride":
            if not data.get("completed", False):
                continue
            parsed_files.append(rel)
            rec = _record_from_engine_b(data, rel)
            if rec["n_start"] == 0:
                contiguous_by_k.setdefault(rec["k"], []).append(rec)
            else:
                probe_slices.append(rec)

    csv_path = RESULTS / "frontier_log.csv"
    if csv_path.is_file():
        with csv_path.open("r", newline="") as f:
            reader = csv.DictReader(f)
            for row in reader:
                try:
                    k_val = int(row["k"])
                    n_start = int(row["n_start"])
                    n_end = int(row["n_end"])
                    n_cert = int(row["n_certified_unbounded_m"])
                except (KeyError, TypeError, ValueError):
                    continue
                rec = {
                    "engine": row["engine"],
                    "k": k_val,
                    "n_start": n_start,
                    "n_end": n_end,
                    "n_certified_unbounded_m": n_cert,
                    "windows_checked": int(row["windows_checked"]),
                    "pruned_lemma1": int(row["pruned_lemma1"]),
                    "pruned_lemma3": int(row["pruned_lemma3"]),
                    "pruned_l1_l3_pct": row["pruned_l1_l3_pct"],
                    "surviving_lower_windows": int(row["surviving_lower_windows"]),
                    "surviving_rate_pct": row["surviving_rate_pct"],
                    "upper_rejected_lemma2": int(row["upper_rejected_lemma2"]),
                    "rej_l2_pct": row["rej_l2_pct"],
                    "candidates_or_hits": int(row["candidates_or_hits"]),
                    "verified_collisions": int(row["verified_collisions"]),
                    "elapsed_sec": row["elapsed_sec"],
                    "throughput_win_per_sec": row["throughput_win_per_sec"],
                    "max_rss_bytes": int(row.get("max_rss_bytes", 0)),
                    "checkpoint_file": row.get("checkpoint_file", ""),
                }
                if n_start == 0:
                    contiguous_by_k.setdefault(k_val, []).append(rec)

    best_rows: List[Dict[str, Any]] = []
    for k_val in sorted(contiguous_by_k.keys()):
        candidates = contiguous_by_k[k_val]
        # Rank by highest certified unbounded-m frontier from 0, then highest bounded m swept,
        # then prefer records that have non-zero max_rss_bytes or explicit checkpoint provenance.
        best = max(
            candidates,
            key=lambda r: (
                int(r["n_certified_unbounded_m"]),
                int(r["n_end"]),
                1 if int(r["max_rss_bytes"]) > 0 else 0,
            ),
        )
        best_rows.append(best)

    # Preserve non-zero max_rss_bytes from any matching pilot/csv entry if missing in ckpt JSON.
    for best in best_rows:
        if int(best["max_rss_bytes"]) == 0:
            for cand in contiguous_by_k[best["k"]]:
                if (
                    cand["engine"] == best["engine"]
                    and cand["n_end"] == best["n_end"]
                    and int(cand["max_rss_bytes"]) > 0
                ):
                    best["max_rss_bytes"] = cand["max_rss_bytes"]
                    break

    with csv_path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_FIELDNAMES)
        writer.writeheader()
        writer.writerows(best_rows)

    return best_rows, probe_slices, parsed_files


def run_independent_bignum_spot_check() -> Dict[str, Any]:
    """Independent pure-Python exact math.lcm verification (zero hashing) for k=5..20, m<=5000."""
    t0 = time.monotonic()
    total_windows = 0
    collisions = 0
    for k in range(5, 21):
        # Zero hashing: sort exact (lcm_int, w) pairs and compare adjacent entries.
        entries = sorted((math.lcm(*range(w + 1, w + k + 1)), w) for w in range(5001))
        total_windows += len(entries)
        i = 0
        n_ent = len(entries)
        while i < n_ent:
            j = i + 1
            while j < n_ent and entries[j][0] == entries[i][0]:
                if entries[j][1] >= entries[i][1] + k:
                    collisions += 1
                j += 1
            i = j
    elapsed = time.monotonic() - t0
    if collisions != 0:
        raise AssertionError(f"Unexpected disjoint collision in k=5..20, m<=5000: {collisions}")
    return {
        "method": "pure_python_math_lcm_sorted_zero_hashing",
        "k_range": [5, 20],
        "m_max": 5000,
        "windows_checked": total_windows,
        "disjoint_collisions_found": collisions,
        "passed": True,
        "elapsed_sec": round(elapsed, 4),
    }


def main() -> int:
    RESULTS.mkdir(parents=True, exist_ok=True)
    best_rows, probe_slices, parsed_files = consolidate_frontiers()
    spot_check = run_independent_bignum_spot_check()

    git_sha = run_capture(["git", "rev-parse", "HEAD"])
    git_branch = run_capture(["git", "branch", "--show-current"])
    git_dirty = bool(run_capture(["git", "status", "--porcelain"]))
    clang_ver = run_capture(["clang++", "--version"]).splitlines()
    cpu_brand = run_capture(["sysctl", "-n", "machdep.cpu.brand_string"])

    sha_targets: Dict[str, Optional[str]] = {
        "verifier/verify_677.py": sha256_file(ROOT / "verifier" / "verify_677.py"),
        "verifier/verify_varlen_677.py": sha256_file(ROOT / "verifier" / "verify_varlen_677.py"),
    }
    for sp in sorted(SRC_DIR.glob("*")):
        if sp.is_file():
            sha_targets[str(sp.relative_to(ROOT))] = sha256_file(sp)
    for bname in ("engine_a", "engine_b", "engine_c"):
        sha_targets[bname] = sha256_file(ROOT / bname)
    sha_targets["results/frontier_log.csv"] = sha256_file(RESULTS / "frontier_log.csv")
    sha_targets["results/varlen_hits.json"] = sha256_file(RESULTS / "varlen_hits.json")

    unbounded_summary = [
        {
            "k": r["k"],
            "n_certified_unbounded_m": r["n_certified_unbounded_m"],
            "engine": r["engine"],
            "checkpoint": r["checkpoint_file"],
        }
        for r in best_rows
        if r["n_certified_unbounded_m"] >= 0
    ]
    bounded_summary = [
        {
            "k": r["k"],
            "m_swept_upper": r["n_end"],
            "n_certified_unbounded_m": r["n_certified_unbounded_m"],
            "engine": r["engine"],
            "checkpoint": r["checkpoint_file"],
        }
        for r in best_rows
        if r["engine"] == "engine_a_zobrist" and r["n_end"] > r["n_certified_unbounded_m"]
    ]

    varlen_summary: Optional[Dict[str, Any]] = None
    varlen_path = RESULTS / "varlen_hits.json"
    if varlen_path.is_file():
        vh = json.loads(varlen_path.read_text())
        varlen_summary = {
            "k_range": [vh.get("k_min"), vh.get("k_max")],
            "l_range": [vh.get("l_min"), vh.get("l_max")],
            "n_range": [vh.get("n_start"), vh.get("n_max")],
            "m_ceiling": vh.get("m_ceiling"),
            "total_hits": len(vh.get("hits", [])),
            "new_discoveries": sum(
                1 for h in vh.get("hits", []) if h.get("classification") == "NEW_DISCOVERY"
            ),
        }

    receipt = {
        "schema": "erdos_677_receipt_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git": {
            "commit_sha": git_sha,
            "branch": git_branch,
            "working_tree_dirty": git_dirty,
        },
        "environment": {
            "os_platform": platform.platform(),
            "machine": platform.machine(),
            "cpu_brand": cpu_brand or platform.processor(),
            "cpu_logical_cores": os.cpu_count(),
            "python_version": sys.version.split()[0],
            "compiler": clang_ver[0] if clang_ver else "unknown",
            "build_flags": "-std=c++23 -O3 -march=native -Wall -Wextra -Werror -pthread",
        },
        "sha256_digests": sha_targets,
        "independent_bignum_spot_check": spot_check,
        "consolidated_frontier_k_count": len(best_rows),
        "parsed_checkpoint_files": parsed_files,
        "unbounded_m_certifications": unbounded_summary,
        "bounded_m_sweeps": bounded_summary,
        "high_n_probe_slices": probe_slices,
        "varlen_engine_c_summary": varlen_summary,
        "honest_scope_statement": (
            "Unbounded-m certifications prove zero disjoint equal-LCM pairs M(n,k)=M(m,k) "
            "(m >= n + k) exist for EVERY n <= n_certified_unbounded_m across ALL m >= n + k, "
            "via exact Lemma 1 horizon bounding, Lemma 2 prime-power exclusion, Lemma 3 reach "
            "pruning, and exhaustive verification. Bounded-m sweeps check all disjoint pairs "
            "with n < m <= n_end; for n > n_certified_unbounded_m, upper windows above n_end "
            "are NOT covered by those sweeps. Engine C variable-length searches are exact up to "
            "m_ceiling (windows whose root exceeds m_ceiling are explicitly skipped and reported). "
            "Computational certification over finite ranges is not a mathematical proof of "
            "Erdos Problem #677."
        ),
    }

    out_path = RESULTS / "RECEIPT.json"
    tmp_path = out_path.with_suffix(".json.tmp")
    tmp_path.write_text(json.dumps(receipt, indent=2) + "\n")
    tmp_path.replace(out_path)

    print(
        f"Consolidated {len(best_rows)} k-frontiers into {RESULTS / 'frontier_log.csv'} "
        f"and wrote {out_path} (spot_check passed={spot_check['passed']})."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
