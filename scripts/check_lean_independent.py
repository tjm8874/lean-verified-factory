#!/usr/bin/env python3
"""Optional Independent Lean 4 Kernel Re-Checker (Gate 1 Stage 2).

Supports re-checking compiled Lean 4 `.olean` environments with an independent
kernel checker (`leanchecker` or `leanexport` -> `con-ron`), preventing
single-kernel trust-base blind spots.
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
from pathlib import Path


def run_independent_checker(spec_dir: Path, checker: str, modules: list[str]) -> dict:
    if not spec_dir.is_dir():
        return {"status": "FAIL", "checker": checker, "detail": f"Spec dir not found: {spec_dir}"}

    if checker == "leanchecker":
        if shutil.which("lake") is None:
            return {"status": "FAIL", "checker": checker, "detail": "`lake` not found on PATH"}
        cmd = ["lake", "env", "leanchecker"] + modules
        proc = subprocess.run(cmd, cwd=str(spec_dir), capture_output=True, text=True)
        return {
            "status": "PASS" if proc.returncode == 0 else "FAIL",
            "checker": checker,
            "returncode": proc.returncode,
            "stdout": proc.stdout[-500:],
            "stderr": proc.stderr[-500:],
        }

    if checker == "con-ron":
        if shutil.which("lake") is None or shutil.which("con-ron") is None:
            return {"status": "FAIL", "checker": checker, "detail": "`lake` or `con-ron` not found on PATH"}
        export_cmd = ["lake", "env", "lean4export"] + modules
        exp = subprocess.run(export_cmd, cwd=str(spec_dir), capture_output=True, text=True)
        if exp.returncode != 0:
            return {"status": "FAIL", "checker": checker, "stage": "lean4export", "stderr": exp.stderr[-500:]}
        chk = subprocess.run(["con-ron"], input=exp.stdout, cwd=str(spec_dir), capture_output=True, text=True)
        return {
            "status": "PASS" if chk.returncode == 0 else "FAIL",
            "checker": checker,
            "returncode": chk.returncode,
            "stdout": chk.stdout[-500:],
            "stderr": chk.stderr[-500:],
        }

    return {"status": "FAIL", "checker": checker, "detail": f"Unsupported checker: {checker}"}


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent Lean 4 kernel re-checker (leanchecker / con-ron).")
    parser.add_argument("spec_dir", help="Lean 4 lake project directory")
    parser.add_argument("--checker", choices=["leanchecker", "con-ron"], default="leanchecker")
    parser.add_argument("--module", action="append", default=[], help="Module(s) to re-check")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    res = run_independent_checker(Path(args.spec_dir), args.checker, list(args.module))
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(f"INDEPENDENT KERNEL CHECK ({res['checker']}): {res['status']}")
        if res["status"] != "PASS":
            print(res.get("detail") or res.get("stderr") or res.get("stdout", ""))
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
