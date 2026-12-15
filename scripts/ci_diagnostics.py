"""Offline CI diagnosis. Only local proposal files can be emitted."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

THRESHOLD = 90
ACTIONS = {
    "generation": "Regenerate the named artifact from the pinned Lean source, inspect the diff and repeat byte comparison.",
    "deterministic": "Compare catalog and HTTP boundary coverage. Add the missing behavioral assertion and rerun Gate 2C.",
    "test": "Reproduce the named test at the same commit, fix the documented contract and rerun the test and full gates.",
}
PATTERNS = {
    "generation": r"^diff --git a/([\w./-]*/generated_[\w.]+) b/\1$",
    "deterministic": r"^AssertionError: Lean theorems missing from internal/api/\*_test.go HTTP boundary suite: \['([\w.]+)'",
    "test": r"^test ([\w:]+) \.\.\. FAILED$",
}


def fingerprint(repo, kind, subject):
    return hashlib.sha256(json.dumps([repo, kind, subject]).encode()).hexdigest()


def diagnose(case):
    repo, sha, log = case["repo"], case["sha"], case["log"]
    if not re.fullmatch("[0-9a-f]{40}", sha) or not re.fullmatch(r"[\w.-]+/[\w.-]+", repo):
        raise ValueError("invalid CI provenance")
    matches = {(k, m) for k, p in PATTERNS.items() for m in re.findall(p, log, re.M)}
    kind, subject = next(iter(matches)) if len(matches) == 1 else ("unknown", "")
    score = {"generation": 95, "deterministic": 95, "test": 50, "unknown": 0}[kind]
    if kind == "test" and (trial := case.get("retry")):
        if trial["sha"] == sha:
            line = "test " + subject + " ... "
            lines = trial["log"].splitlines()
            if line + "ok" in lines and line + "FAILED" not in lines:
                kind, score = "flake", 0
            elif line + "FAILED" in lines and line + "ok" not in lines:
                score = 95
    key = fingerprint(repo, kind, subject)
    return dict(run=case["run"], repo=repo, sha=sha, kind=kind, subject=subject,
                key=key, confidence=score, proposal=ACTIONS[kind] if score >= THRESHOLD else None)


def followup(records, n):
    """For each externally accepted proposal, take distinct later runs of the same check."""
    if type(n) is not int or n < 1:
        raise ValueError("invalid observation window")
    states = {}
    for item in records:
        key = item["key"]
        if key in states:
            raise ValueError("duplicate application")
        checks = {}
        for check in item["checks"]:
            seq, outcome = check["sequence"], check["outcome"]
            if seq <= item["applied_after"] or check["scope"] != item["scope"]:
                continue
            if outcome not in ("pass", "inconclusive", "recurrence"):
                raise ValueError("unknown outcome")
            if checks.setdefault(seq, outcome) != outcome:
                raise ValueError("conflicting observations")
        if not re.fullmatch("[0-9a-f]{64}", key):
            raise ValueError("invalid failure key")
        history = [checks[i] for i in sorted(checks)]
        states[key] = ("recurred" if "recurrence" in history else
                       "confirmed" if history.count("pass") >= n else "pending")
    counts = Counter(states.values())
    return dict(window=n, states=states, counts={k: counts[k] for k in ("confirmed", "recurred", "pending")})


def report(data, drafts=None):
    rows = [diagnose(c) for c in data["failures"]]
    ledger = followup(data["applications"], data["window"])
    if drafts is not None:
        drafts.mkdir()
        seen = set()
        for row in rows:
            if not row["proposal"] or row["key"] in seen:
                continue
            seen.add(row["key"])
            path = drafts / (row["key"] + ".md")
            path.write_text("# CI investigation draft\n\n"
                            f"{row['repo']} at {row['sha']} · {row['kind']} · `{row['subject']}`\n\n"
                            f"{row['proposal']}\n\nRequires passing gates and human approval.\n")
    return dict(diagnoses=rows, followup=ledger)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--drafts", type=Path)
    args = parser.parse_args()
    print(json.dumps(report(json.loads(args.input.read_text()), args.drafts), indent=2, sort_keys=True))
