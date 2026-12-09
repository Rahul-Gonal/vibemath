#!/usr/bin/env python3
"""
Clean Git + SHA-256 receipt builder for WoW II Conjecture 40 verification runs.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import platform
import stat
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence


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


def git_info(repo_root: Path) -> Dict[str, Any]:
    def run_git(args: List[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            ["git", *args],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )

    branch_cp = run_git(["rev-parse", "--abbrev-ref", "HEAD"])
    branch = branch_cp.stdout.strip() if branch_cp.returncode == 0 else None

    head_cp = run_git(["rev-parse", "HEAD"])
    commit = head_cp.stdout.strip() if head_cp.returncode == 0 else None

    status_cp = run_git(["status", "--porcelain"])
    status_lines = [
        line for line in status_cp.stdout.splitlines() if line.strip()
    ]
    working_tree_dirty = len(status_lines) > 0

    return {
        "branch": branch,
        "commit": commit,
        "working_tree_dirty": working_tree_dirty,
        "dirty_entries": status_lines,
    }


def collect_hashes(repo_root: Path) -> Dict[str, Dict[str, Any]]:
    targets = [
        "Makefile",
        "verifier/verify_40.py",
        "src/oracle_40.hpp",
        "src/oracle_40.cpp",
        "src/cegar_40.py",
        "src/engine_40_tabu.cpp",
        "tests/test_suite.py",
        "scripts/generate_receipt.py",
        "build/liboracle40.dylib",
        "build/liboracle40_asan.dylib",
        "build/engine_40_tabu",
        "build/engine_40_tabu_asan",
    ]
    results_dir = repo_root / "results"
    if results_dir.exists():
        for p in sorted(results_dir.iterdir()):
            if p.is_file() and p.name != "receipt.json" and not p.name.startswith("."):
                targets.append(f"results/{p.name}")

    hashes: Dict[str, Dict[str, Any]] = {}
    for rel in targets:
        p = repo_root / rel
        if p.exists() and p.is_file():
            st = p.stat()
            hashes[rel] = {
                "sha256": sha256_file(p),
                "bytes": st.st_size,
                "mode": oct(stat.S_IMODE(st.st_mode)),
            }
    return hashes


def build_receipt(repo_root: Path) -> Dict[str, Any]:
    verifier = repo_root / "verifier" / "verify_40.py"
    verifier_readonly = False
    if verifier.exists():
        verifier_readonly = (stat.S_IMODE(verifier.stat().st_mode) & 0o222) == 0

    return {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "platform": {
            "system": platform.system(),
            "machine": platform.machine(),
            "python": platform.python_version(),
        },
        "git": git_info(repo_root),
        "verifier_readonly": verifier_readonly,
        "files": collect_hashes(repo_root),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate Git + SHA-256 verification receipt."
    )
    parser.add_argument(
        "--out",
        type=str,
        default=str(REPO_ROOT / "results" / "receipt.json"),
        help="Output JSON path (default: results/receipt.json)",
    )
    parser.add_argument(
        "--require-clean",
        action="store_true",
        help="Exit nonzero if working_tree_dirty is True",
    )
    args = parser.parse_args(argv)

    receipt = build_receipt(REPO_ROOT)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = out_path.parent / f".{out_path.name}.tmp.{os.getpid()}"
    with open(tmp_path, "w", encoding="utf-8") as fh:
        json.dump(receipt, fh, indent=2)
        fh.flush()
        os.fsync(fh.fileno())
    os.replace(tmp_path, out_path)

    dirty = receipt["git"]["working_tree_dirty"]
    print(
        f"[receipt] wrote {out_path} branch={receipt['git']['branch']} "
        f"commit={receipt['git']['commit']} working_tree_dirty={dirty} "
        f"verifier_readonly={receipt['verifier_readonly']} "
        f"files={len(receipt['files'])}"
    )
    if args.require_clean and dirty:
        print("[receipt] ERROR: working tree is dirty", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
