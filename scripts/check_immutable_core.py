#!/usr/bin/env python3
"""Immutable Core Guard (Gate 2 / Gate 5).

Prevents autonomous agents from weakening axioms, golden tests, CI gates,
or CODEOWNERS unless an explicit human override is present.
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import os
import subprocess
import sys

DEFAULT_PROTECTED = [
    "CODEOWNERS",
    ".github/CODEOWNERS",
    ".github/workflows/*",
    "ci/*",
    "spec/**/Axioms.lean",
    "benches/goldens/*",
    "tests/goldens/*",
]


def changed_files(base_ref: str) -> list[str]:
    out = subprocess.check_output(
        ["git", "diff", "--name-only", base_ref],
        text=True,
    )
    return [line.strip() for line in out.splitlines() if line.strip()]


def match_protected(files: list[str], patterns: list[str]) -> list[str]:
    hits: list[str] = []
    for f in files:
        if any(fnmatch.fnmatch(f, pat) for pat in patterns):
            hits.append(f)
    return hits


def main() -> int:
    parser = argparse.ArgumentParser(description="Block unauthorized edits to immutable core files.")
    parser.add_argument("--base", default="HEAD", help="Git ref to diff against (default: HEAD)")
    parser.add_argument("--files", nargs="*", help="Explicit file list (skips git diff; useful for tests/CI)")
    parser.add_argument("--protect", action="append", default=[], help="Additional glob pattern to protect")
    parser.add_argument("--override-env", default="HUMAN_CORE_OVERRIDE", help="Env var allowing override when set to 1/true")
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON")
    args = parser.parse_args()

    patterns = DEFAULT_PROTECTED + args.protect
    files = args.files if args.files is not None else changed_files(args.base)
    hits = match_protected(files, patterns)
    override = os.environ.get(args.override_env, "").lower() in {"1", "true", "yes"}

    passed = (len(hits) == 0) or override
    result = {
        "status": "PASS" if passed else "FAIL",
        "override_active": override,
        "protected_hits": hits,
    }
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        if not hits:
            print("IMMUTABLE CORE PASS (0 protected files touched)")
        elif override:
            print(f"IMMUTABLE CORE OVERRIDE ACTIVE ({len(hits)} protected files allowed)")
        else:
            print("IMMUTABLE CORE FAIL: protected files modified without human-core-override:")
            for h in hits:
                print(f"  - {h}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
