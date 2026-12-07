#!/usr/bin/env python3
"""Lean 4 Whole-Workspace Axiom & Proof Integrity Audit (Gate 1).

Scans all `.lean` files under a spec root for:
  - `sorry` or `admit` (forbidden everywhere)
  - `axiom` declarations outside an explicit allowlist file (e.g., Axioms.lean)
  - `native_decide` usage (trust-base expansion; flagged unless explicitly allowed)
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

SORRY_RE = re.compile(r"\b(?:sorry|admit)\b")
AXIOM_RE = re.compile(r"^\s*(?:private\s+)?axiom\s+([A-Za-z0-9_.']+)")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")


def strip_lean_comments(text: str) -> list[tuple[int, str]]:
    """Strip `--` line comments and nested `/- ... -/` block comments while preserving line numbers."""
    out: list[tuple[int, str]] = []
    depth = 0
    for lineno, raw in enumerate(text.splitlines(), 1):
        i = 0
        n = len(raw)
        buf: list[str] = []
        while i < n:
            if depth == 0 and raw[i:i + 2] == "--":
                break
            if raw[i:i + 2] == "/-":
                depth += 1
                i += 2
                continue
            if depth > 0 and raw[i:i + 2] == "-/":
                depth -= 1
                i += 2
                continue
            if depth == 0:
                buf.append(raw[i])
            i += 1
        out.append((lineno, "".join(buf)))
    return out


def audit_lean_dir(root: Path, allowed_axiom_files: set[str], allow_native_decide: bool) -> dict:
    findings: list[dict] = []
    file_count = 0
    for fp in sorted(root.rglob("*.lean")):
        if ".lake" in fp.parts:
            continue
        file_count += 1
        text = fp.read_text(encoding="utf-8", errors="replace")
        for lineno, line in strip_lean_comments(text):
            if SORRY_RE.search(line):
                findings.append({"file": str(fp), "line": lineno, "rule": "sorry_or_admit", "detail": line.strip()[:120]})
            m = AXIOM_RE.match(line)
            if m and fp.name not in allowed_axiom_files:
                findings.append({"file": str(fp), "line": lineno, "rule": "unapproved_axiom", "detail": m.group(1)})
            if not allow_native_decide and NATIVE_DECIDE_RE.search(line):
                findings.append({"file": str(fp), "line": lineno, "rule": "native_decide", "detail": line.strip()[:120]})
    return {
        "status": "PASS" if not findings else "FAIL",
        "files_scanned": file_count,
        "violations": len(findings),
        "findings": findings,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit Lean 4 modules for sorry, axioms, and native_decide.")
    parser.add_argument("spec_dir", help="Root directory containing .lean files")
    parser.add_argument("--allow-axioms-in", action="append", default=["Axioms.lean"], help="Filenames permitted to declare axioms")
    parser.add_argument("--allow-native-decide", action="store_true", help="Allow native_decide without failing")
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON")
    args = parser.parse_args()

    res = audit_lean_dir(Path(args.spec_dir), set(args.allow_axioms_in), args.allow_native_decide)
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        if res["status"] == "PASS":
            print(f"LEAN AXIOM AUDIT PASS ({res['files_scanned']} files, 0 violations)")
        else:
            print(f"LEAN AXIOM AUDIT FAIL ({res['violations']} violations in {res['files_scanned']} files):")
            for f in res["findings"]:
                print(f"  [{f['rule']}] {f['file']}:{f['line']} -> {f['detail']}")
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
