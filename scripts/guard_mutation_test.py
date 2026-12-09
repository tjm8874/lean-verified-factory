#!/usr/bin/env python3
"""Guard Mutation Test Runner (Gate 3 — Catches Dead/Bypassed Guards).

Reads a TOML catalog (`guards.toml`) describing critical safety/verification
guards and single-point mutations that intentionally break each guard.
For each entry:
  1. Verifies the target file exists and contains `target` exactly once.
  2. Temporarily mutates `target` -> `replacement` (always restored in `finally`).
  3. Runs `test_cmd`; the mutation is KILLED (PASS) iff `test_cmd` exits non-zero.
  4. If `test_cmd` still passes (SURVIVED), the guard is dead/untested -> FAIL!
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tomllib
from pathlib import Path


def run_guard_mutations(catalog_path: Path, repo_root: Path) -> dict:
    data = tomllib.loads(catalog_path.read_text(encoding="utf-8"))
    guards = data.get("guard", [])
    if not guards:
        return {"status": "FAIL", "total": 0, "killed": 0, "survived": 0, "results": [{"error": "No [[guard]] entries in catalog"}]}

    results: list[dict] = []
    killed = 0
    survived = 0

    for entry in guards:
        gid = entry["id"]
        rel_file = entry["file"]
        target = entry["target"]
        replacement = entry["replacement"]
        test_cmd = entry["test_cmd"]
        fp = (repo_root / rel_file).resolve()

        if not fp.is_file():
            survived += 1
            results.append({"id": gid, "status": "MISSING_FILE", "file": rel_file})
            continue

        orig_bytes = fp.read_bytes()
        orig_text = orig_bytes.decode("utf-8")
        count = orig_text.count(target)
        if count != 1:
            survived += 1
            results.append({"id": gid, "status": "AMBIGUOUS_OR_MISSING_TARGET", "file": rel_file, "matches": count})
            continue

        mutated = orig_text.replace(target, replacement, 1)
        child_env = dict(os.environ)
        child_env.pop("GUARD_MUTATION_CATALOG", None)
        try:
            fp.write_bytes(mutated.encode("utf-8"))
            try:
                proc = subprocess.run(
                    test_cmd,
                    shell=True,
                    cwd=str(repo_root),
                    env=child_env,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
            except subprocess.TimeoutExpired as exc:
                survived += 1
                results.append({"id": gid, "status": "TIMEOUT", "detail": f"Timed out after {exc.timeout}s"})
                continue
            if proc.returncode != 0:
                killed += 1
                results.append({"id": gid, "status": "KILLED", "returncode": proc.returncode})
            else:
                survived += 1
                results.append({"id": gid, "status": "SURVIVED", "detail": "Test command still passed after breaking guard!"})
        finally:
            fp.write_bytes(orig_bytes)

    return {
        "status": "PASS" if survived == 0 else "FAIL",
        "total": len(guards),
        "killed": killed,
        "survived": survived,
        "results": results,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run guard mutation tests from a TOML catalog.")
    parser.add_argument("--catalog", required=True, help="Path to guards.toml")
    parser.add_argument("--root", default=".", help="Repository root directory")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    res = run_guard_mutations(Path(args.catalog), Path(args.root))
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(f"GUARD MUTATION {res['status']} ({res['killed']}/{res['total']} killed, {res['survived']} survived)")
        for r in res["results"]:
            if r["status"] != "KILLED":
                print(f"  [{r['status']}] {r.get('id', '?')}: {r.get('detail') or r.get('file', '')}")
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
