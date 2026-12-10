#!/usr/bin/env python3
"""Optional Independent Lean 4 Kernel Re-Checker & Symbol-Isolated Comparator (Gate 1 Stage 2).

Supports:
  - `leanchecker`: independent `.olean` kernel re-check
  - `con-ron`: `lean4export` -> `con-ron` independent kernel re-check
  - `comparator`: environment-isolated Challenge (trusted spec) vs Submission (proof)
    comparison, detecting symbol/definition/typeclass-instance shadowing and
    optionally invoking `lake comparator` when available.
"""
from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

from check_lean_axioms import strip_lean_comments

DEF_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*(?:def|abbrev|structure|inductive|class|instance|opaque)\s+([A-Za-z0-9_.']+)"
)
LOCAL_INSTANCE_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*local\s+instance\b")


def _extract_defined_symbols(lean_file: Path) -> set[str]:
    syms: set[str] = set()
    for _, line in strip_lean_comments(lean_file.read_text(encoding="utf-8", errors="replace")):
        m = DEF_DECL_RE.match(line)
        if m:
            syms.add(m.group(1))
    return syms


def compare_isolated_spec(challenge_path: Path, submission_path: Path, spec_dir: Path | None = None) -> dict:
    """Detect symbol/typeclass shadowing between a trusted Challenge spec and a Submission proof file."""
    if not challenge_path.is_file() or not submission_path.is_file():
        return {"status": "FAIL", "checker": "comparator", "detail": "Challenge or submission file not found"}

    challenge_syms = _extract_defined_symbols(challenge_path)
    submission_text = submission_path.read_text(encoding="utf-8", errors="replace")
    findings: list[dict] = []

    for lineno, line in strip_lean_comments(submission_text):
        m = DEF_DECL_RE.match(line)
        if m and m.group(1) in challenge_syms:
            findings.append({
                "file": submission_path.name,
                "line": lineno,
                "rule": "symbol_shadowing",
                "detail": f"Submission redefines trusted spec symbol `{m.group(1)}`",
            })
        if LOCAL_INSTANCE_RE.match(line):
            findings.append({
                "file": submission_path.name,
                "line": lineno,
                "rule": "local_instance_shadowing",
                "detail": line.strip()[:120],
            })

    # If `lake comparator` is available and spec_dir is given, also invoke it
    lake_comparator_ran = False
    if not findings and spec_dir is not None and shutil.which("comparator") is not None:
        proc = subprocess.run(
            ["comparator", str(challenge_path), str(submission_path)],
            cwd=str(spec_dir),
            capture_output=True,
            text=True,
        )
        lake_comparator_ran = True
        if proc.returncode != 0:
            findings.append({
                "rule": "comparator_mismatch",
                "detail": (proc.stderr or proc.stdout).strip()[:240],
            })

    return {
        "status": "PASS" if not findings else "FAIL",
        "checker": "comparator",
        "challenge_symbols": len(challenge_syms),
        "external_comparator_ran": lake_comparator_ran,
        "violations": len(findings),
        "findings": findings,
    }


def run_independent_checker(
    spec_dir: Path,
    checker: str,
    modules: list[str],
    challenge: Path | None = None,
    submission: Path | None = None,
) -> dict:
    if checker == "comparator":
        if challenge is None or submission is None:
            return {"status": "FAIL", "checker": checker, "detail": "--challenge and --submission are required for comparator"}
        return compare_isolated_spec(challenge, submission, spec_dir if spec_dir.is_dir() else None)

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
    parser = argparse.ArgumentParser(description="Independent Lean 4 kernel re-checker & isolated comparator.")
    parser.add_argument("spec_dir", help="Lean 4 lake project directory")
    parser.add_argument("--checker", choices=["leanchecker", "con-ron", "comparator"], default="leanchecker")
    parser.add_argument("--module", action="append", default=[], help="Module(s) to re-check")
    parser.add_argument("--challenge", help="Trusted specification .lean file (for --checker comparator)")
    parser.add_argument("--submission", help="Submission proof .lean file (for --checker comparator)")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    res = run_independent_checker(
        Path(args.spec_dir),
        args.checker,
        list(args.module),
        challenge=Path(args.challenge) if args.challenge else None,
        submission=Path(args.submission) if args.submission else None,
    )
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(f"INDEPENDENT KERNEL CHECK ({res['checker']}): {res['status']}")
        if res["status"] != "PASS":
            print(res.get("detail") or res.get("stderr") or res.get("stdout", ""))
            for f in res.get("findings", []):
                print(f"  [{f['rule']}] {f.get('file', '')}:{f.get('line', '')} -> {f['detail']}")
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
