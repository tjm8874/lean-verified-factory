#!/usr/bin/env python3
"""Measure proof reuse on body-only rewrites of the pinned public Quota example."""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from check_lean_native import TOOLCHAIN, digest, require

PROJECT = Path(__file__).resolve().parents[1] / "examples/lean-native"
POLICY = PROJECT / "Quota/Policy.lean"
# Original Policy.lean from ef192e5319ee855a6f18828c98a8eedbe5f7c528.
BASE_SHA256 = "a6ac273f46e1b7afc042f8104ff1ede6635e49886e955b45916a9358700bb074"
OLD = "  simp [fits]\n"
NEW = "  simp only [fits, decide_eq_true_eq] <;> omega\n"
ORIGINAL = "used + request ≤ limit"
REWRITES = {
    "original": ORIGINAL,
    "commute": "request + used ≤ limit",
    "successor": "used + request < limit + 1",
    "remaining": "used ≤ limit ∧ request ≤ limit - used",
    "strict": "used + request < limit",
}


def templates(data):
    text = data.decode("utf-8")
    legacy = text.replace(NEW, OLD)
    require(digest(legacy.encode()) == BASE_SHA256, "published Quota fixture drift")
    return {"legacy": legacy, "stable": text}


def check(folder, name, source, declarations):
    """Only a genuine proof failure counts as non-reuse. Infrastructure errors abort."""
    path = folder / f"{name}.lean"
    source += "".join(f"\n#print axioms Quota.{decl}\n" for decl in declarations)
    path.write_bytes(source.encode())
    run = subprocess.run(
        ["lean", "--json", "-j1", "-DwarningAsError=true", path.name],
        cwd=folder,
        env={**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN},
        text=True,
        capture_output=True,
        timeout=60,
    )
    messages = [json.loads(line) for line in run.stdout.splitlines() if line.strip()]
    errors = [m for m in messages if m["severity"] == "error"]
    if run.returncode or errors:
        if run.returncode == 1 and errors and all(
            m["kind"] == "Tactic.unsolvedGoals"
            or m["data"].startswith("omega could not prove the goal")
            or (name == "Counterexample" and m["data"].endswith("is false"))
            for m in errors
        ):
            return False
        raise RuntimeError(f"invalid Lean trial {name}: {run.stdout} {run.stderr}")
    for decl in declarations:
        reports = [m["data"] for m in messages if m["data"].startswith(f"'Quota.{decl}' ")]
        require(len(reports) == 1, f"missing axiom check for {decl}")
        if reports[0].endswith("does not depend on any axioms"):
            continue
        match = re.search(r"depends on axioms: \[(.+)\]$", reports[0])
        require(
            match and set(match[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"},
            f"unexpected axiom report: {reports[0]}",
        )
    return True


def rewrite(source, body):
    anchor = f"  decide ({ORIGINAL})\n"
    require(source.count(anchor) == 1, "missing unique body")
    return source.replace(anchor, f"  decide ({body})\n")


def classify(folder, definition, body):
    # Neither proof under test, nor even its theorem statement, is present here.
    candidate = rewrite(definition, body).split("namespace Quota\n")[1]
    pair = definition + candidate.replace("def fits ", "def candidate ")
    same = pair + """theorem agrees (a b c : Nat) : fits a b c = candidate a b c := by
  apply Bool.eq_iff_iff.mpr
  simp only [fits, candidate, decide_eq_true_eq] <;> omega
end Quota
"""
    if check(folder, "Equivalence", same, ["agrees"]):
        return "equivalent"
    witness = pair + """theorem differs : fits 0 1 1 ≠ candidate 0 1 1 := by
  decide
end Quota
"""
    if check(folder, "Counterexample", witness, ["differs"]):
        return "different"
    return "unproved"


def audit():
    require((PROJECT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "toolchain drift")
    variants = templates(POLICY.read_bytes())
    definition = variants["stable"].split("theorem fits_iff")[0]
    frozen = {k: v[len(definition):] for k, v in variants.items()}
    rows = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        version = subprocess.check_output(
            ["lean", "--version"], cwd=folder, text=True, timeout=30,
            env={**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN},
        )
        require(version.startswith("Lean (version 4.36.0,"), "expected Lean 4.36.0")
        for name, body in REWRITES.items():
            relation = classify(folder, definition, body)
            row = {"body": body, "relation": relation}
            if relation == "different":
                row["witness"] = [0, 1, 1]
            for label, template in variants.items():
                trial = rewrite(template, body)
                require(trial.endswith(frozen[label]), "candidate changed a theorem or its proof")
                row[label] = check(folder, "Policy", trial, ["fits_iff", "boundary"])
            rows[name] = row
    eligible = [r for k, r in rows.items() if k != "original" and r["relation"] == "equivalent"]
    reused = {label: sum(r[label] for r in eligible) for label in variants}
    passed = (
        rows["original"]["relation"] == "equivalent"
        and all(rows["original"][label] for label in variants)
        and rows["strict"]["relation"] == "different"
        and not any(rows["strict"][label] for label in variants)
        and len(eligible) == 3
        and reused == {"legacy": 0, "stable": 3}
    )
    return {
        "passed": passed,
        "lean_toolchain": TOOLCHAIN,
        "cases": rows,
        "eligible": len(eligible),
        "reused": reused,
        "policy_sha256": {k: digest(v.encode()) for k, v in variants.items()},
        "theorems_and_proofs_sha256": {k: digest(v.encode()) for k, v in frozen.items()},
    }


if __name__ == "__main__":
    report = audit()
    print(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True))
    raise SystemExit(0 if report["passed"] else 1)
