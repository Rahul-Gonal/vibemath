#!/usr/bin/env python3
"""Generate clean Git + SHA-256 verification receipt for Conjecture 189."""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import stat
import subprocess
import tempfile
from pathlib import Path
from typing import Dict, List, Optional


REPO_ROOT = Path(__file__).resolve().parent.parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def git_cmd(args: List[str]) -> Optional[str]:
    try:
        p = subprocess.run(
            ["git"] + args,
            cwd=str(REPO_ROOT),
            text=True,
            capture_output=True,
            check=False,
        )
        if p.returncode != 0:
            return None
        return p.stdout.strip()
    except OSError:
        return None


def build_receipt(
    assumes_easwar_johari: bool = True,
    results_dir: str = "results",
    out_path: Optional[str] = None,
) -> Dict[str, object]:
    branch = (
        git_cmd(["rev-parse", "--abbrev-ref", "HEAD"])
        or git_cmd(["symbolic-ref", "--short", "HEAD"])
        or "unknown"
    )
    commit = git_cmd(["rev-parse", "HEAD"]) or "UNCOMMITTED"
    porcelain = git_cmd(["status", "--porcelain"])
    if porcelain is None:
        dirty_files: List[str] = []
        working_tree_dirty = True
    else:
        dirty_files = [ln for ln in porcelain.splitlines() if ln.strip()]
        working_tree_dirty = len(dirty_files) > 0 or commit == "UNCOMMITTED"

    tracked_paths = [
        "verifier/verify_189.py",
        "src/oracle_core.hpp",
        "src/oracle_core.cpp",
        "src/cegar_sat.py",
        "src/engine_dense_sample.cpp",
        "tests/test_suite.py",
        "tests/test_oracle_asan.cpp",
        "scripts/generate_receipt.py",
        "Makefile",
    ]
    artifacts = [
        "build/liboracle189.dylib",
        "build/liboracle189_asan.dylib",
        "build/engine_dense_sample",
        "build/engine_dense_sample_asan",
        "build/test_oracle_asan",
    ]

    hashes: Dict[str, Dict[str, object]] = {}
    for rel in tracked_paths + artifacts:
        p = REPO_ROOT / rel
        if p.exists() and p.is_file():
            mode = stat.S_IMODE(p.stat().st_mode)
            hashes[rel] = {
                "sha256": sha256_file(p),
                "bytes": p.stat().st_size,
                "mode": oct(mode),
            }

    res_dir = REPO_ROOT / results_dir
    result_hashes: Dict[str, Dict[str, object]] = {}
    if res_dir.exists():
        for p in sorted(res_dir.iterdir()):
            if p.is_file() and p.name != "RECEIPT.json" and not p.name.endswith(".tmp"):
                result_hashes[f"{results_dir}/{p.name}"] = {
                    "sha256": sha256_file(p),
                    "bytes": p.stat().st_size,
                }

    verifier_path = REPO_ROOT / "verifier/verify_189.py"
    verifier_readonly = (
        verifier_path.exists() and (stat.S_IMODE(verifier_path.stat().st_mode) & 0o222) == 0
    )

    receipt: Dict[str, object] = {
        "schema": "wotw2-conj189-receipt-v1",
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "assumes_easwar_johari": assumes_easwar_johari,
        "git": {
            "branch": branch,
            "commit": commit,
            "working_tree_dirty": working_tree_dirty,
            "dirty_entries": dirty_files,
        },
        "verifier_locked_readonly": verifier_readonly,
        "source_and_binary_sha256": hashes,
        "results_sha256": result_hashes,
    }

    target = Path(out_path) if out_path else (res_dir / "RECEIPT.json")
    target.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix="RECEIPT.", suffix=".tmp", dir=str(target.parent))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(receipt, fh, indent=2)
            fh.write("\n")
        os.replace(tmp_name, target)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise

    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate SHA-256 + Git receipt for Conjecture 189")
    parser.add_argument(
        "--no-ej",
        action="store_true",
        help="Record assumes_easwar_johari=false in receipt",
    )
    parser.add_argument("--results-dir", type=str, default="results")
    parser.add_argument("--out", type=str, default=None)
    args = parser.parse_args()

    rec = build_receipt(
        assumes_easwar_johari=not args.no_ej,
        results_dir=args.results_dir,
        out_path=args.out,
    )
    print(
        f"[RECEIPT] branch={rec['git']['branch']} commit={rec['git']['commit']} "
        f"dirty={rec['git']['working_tree_dirty']} "
        f"assumes_ej={rec['assumes_easwar_johari']} "
        f"verifier_locked={rec['verifier_locked_readonly']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
