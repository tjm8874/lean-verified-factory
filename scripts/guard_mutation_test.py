#!/usr/bin/env python3
"""Guard Mutation Test Runner (Gate 3 — Catches Dead/Bypassed Guards).

Reads a TOML catalog (`guards.toml`) describing critical safety/verification
guards and single-point mutations that intentionally break each guard.
For each entry:
  1. Verifies the target file exists and contains `target` exactly once.
  2. Runs the test on the original file and requires a passing baseline.
  3. Temporarily mutates `target` -> `replacement` (always restored in `finally`).
  4. Requires a nonzero test exit and, when configured, expected_failure_line
     as a complete output line from the failed test.
  5. If `test_cmd` still passes (SURVIVED), the guard is dead/untested -> FAIL!
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tomllib
from pathlib import Path


def _run_probe(command: str, root: Path, env: dict[str, str]) -> subprocess.CompletedProcess:
    return subprocess.run(
        command, shell=True, cwd=root, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, errors="replace", timeout=120,
    )


def run_guard_mutations(catalog_path: Path, repo_root: Path) -> dict:
    data = tomllib.loads(catalog_path.read_text(encoding="utf-8"))
    guards = list(data.get("guard", []))
    # Each enrolled decision needs a positive reference and both negative
    # boundary probes. A missing probe or a mere crash is not evidence.
    enrolled = data.get("required_pairs", [])
    pairs = data.get("pair", [])
    ids = [entry["id"] for entry in pairs]
    if (len(ids) != len(set(ids)) or sorted(enrolled) != sorted(ids)
            or any(not p.get("expected_failure_line") or p["target"].count(" >= ") != 1 for p in pairs)):
        return {"status": "FAIL", "total": 0, "killed": 0, "survived": 0,
                "results": [{"id": "pairs", "status": "INVALID_SPEC_PAIR"}]}
    for pair in pairs:
        for kind, op in (("strict", " > "), ("reversed", " <= ")):
            guards.append(dict(pair, id=pair["id"] + "/" + kind,
                               replacement=pair["target"].replace(" >= ", op)))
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
        # Same-size mutations can otherwise hit the positive run's bytecode.
        child_env["PYTHONPYCACHEPREFIX"] = str(repo_root / ".guard-no-cache")
        child_env["PYTHONDONTWRITEBYTECODE"] = "1"
        expected = entry.get("expected_failure_line")
        if expected is not None and (
            not isinstance(expected, str) or not expected.strip() or expected.splitlines() != [expected]
        ):
            survived += 1
            results.append({"id": gid, "status": "INVALID_EXPECTATION", "detail": "Expected one nonempty output line"})
            continue
        try:
            baseline = _run_probe(test_cmd, repo_root, child_env)
            if baseline.returncode:
                survived += 1
                results.append({"id": gid, "status": "BASELINE_FAILED", "returncode": baseline.returncode,
                                "detail": baseline.stdout[-500:]})
                continue
            if expected is not None and expected in baseline.stdout.splitlines():
                survived += 1
                results.append({"id": gid, "status": "INVALID_EXPECTATION",
                                "detail": "Expected failure line already present on the passing baseline"})
                continue
            try:
                fp.write_bytes(mutated.encode("utf-8"))
                proc = _run_probe(test_cmd, repo_root, child_env)
            finally:
                fp.write_bytes(orig_bytes)
        except subprocess.TimeoutExpired as exc:
            survived += 1
            results.append({"id": gid, "status": "TIMEOUT", "detail": f"Timed out after {exc.timeout}s"})
            continue
        evidence = dict(reference_sha256=hashlib.sha256(orig_bytes).hexdigest(),
                        mutant_sha256=hashlib.sha256(mutated.encode()).hexdigest(),
                        baseline_returncode=baseline.returncode)
        if proc.returncode == 0:
            survived += 1
            results.append({**evidence, "id": gid, "status": "SURVIVED", "detail": "Test passed with the mutation"})
        elif expected is not None and expected not in proc.stdout.splitlines():
            survived += 1
            results.append({**evidence, "id": gid, "status": "UNEXPECTED_FAILURE", "returncode": proc.returncode,
                            "detail": proc.stdout[-500:]})
        else:
            killed += 1
            results.append({**evidence, "id": gid, "status": "KILLED", "returncode": proc.returncode})

    return {
        "status": "PASS" if survived == 0 else "FAIL",
        "catalog_sha256": hashlib.sha256(catalog_path.read_bytes()).hexdigest(),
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
