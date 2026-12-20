#!/usr/bin/env python3
"""Audit disagreement evidence and route ambiguous witnesses to #60, without approving specs."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from datetime import date
import json
from pathlib import Path
import re
import subprocess
import sys

import check_spec_clarification as clarification
from check_spec_clarification import encoded, require, unique

FIELDS = {
    "id", "date", "source", "issue", "requirement", "rationale", "cause",
    "domain", "depth", "input", "reference", "candidate", "allowed",
}
CAUSES = ("boundary", "missing_guard", "missing_key", "lost_residual")
PIN = re.compile(r"https://github\.com/[\w.-]+/[\w.-]+/blob/[0-9a-f]{40}/[^\s#]+#L\d+(?:-L\d+)?")
ROUTES = {
    (False, True): ("reference_error", "human_issue_review"),
    (True, True): ("alternative", "clarify"),
    (True, False): ("candidate_failure", "reject_candidate"),
}


def classify(row):
    require(isinstance(row, dict) and FIELDS <= row.keys(), "missing evidence")
    for field in ("id", "date", "source", "requirement", "rationale", "cause", "domain"):
        require(isinstance(row[field], str) and row[field].strip(), f"empty {field}")
    require(date.fromisoformat(row["date"]).isoformat() == row["date"], "invalid date")
    require(PIN.fullmatch(row["source"]), "expected a pinned requirement with lines")
    require(type(row["issue"]) is int and row["issue"] > 0, "invalid issue")
    require(row["cause"] in CAUSES, "unknown cause")
    require(type(row["depth"]) is int and row["depth"] >= 1, "invalid depth")
    witness = row["input"]
    require(witness is not None and witness not in ("", [], {}), "missing witness")
    require(isinstance(row["allowed"], list) and row["allowed"], "missing allowed outputs")
    # Preserve JSON types, including the distinction between false and 0.
    ref, candidate = encoded(row["reference"]), encoded(row["candidate"])
    require(ref != candidate, "expected a disagreement")
    allowed = set(map(encoded, row["allowed"]))
    match = (ref in allowed, candidate in allowed)
    require(match in ROUTES, "neither output satisfies the cited requirement")
    kind, action = ROUTES[match]
    extra = {"topic", "basis_sha256"} if kind == "alternative" else set()
    require(row.keys() == FIELDS | extra, "unexpected fields or missing #60 binding")
    return {**row, "classification": kind, "action": action}


def handoff(rows, directory):
    require(directory is not None, "alternatives require --clarification-dir")
    result = clarification.check(directory)
    topics = {t["id"]: t for t in result["topics"]}
    for row in rows:
        topic = topics.get(row["topic"])
        require(
            row["basis_sha256"] == result["basis_sha256"]
            and topic and topic["status"] in ("pending", "answered", "stale")
            and "input" in topic
            and encoded([topic["input"], topic["A"], topic["B"]])
            == encoded([row["input"], row["reference"], row["candidate"]]),
            f"{row['id']}: #60 evidence mismatch",
        )
        row["clarification"] = {**topic, "gate": result["status"]}
        if result["status"] == "final":
            row["action"] = "rescore_after_decision"


def audit(cases, directory=None):
    require(isinstance(cases, list) and cases, "expected nonempty ledger")
    rows = [classify(case) for case in cases]
    require(len({r["id"] for r in rows}) == len(rows), "duplicate case")
    pending = [r for r in rows if r["classification"] == "alternative"]
    if pending:
        handoff(pending, directory)
    timeline = defaultdict(Counter)
    for row in rows:
        timeline[row["date"]][row["cause"]] += 1
    return {
        "scope": "witness_only",
        "cases": rows,
        "classifications": Counter(r["classification"] for r in rows),
        "causes_by_date": {
            day: {cause: totals[cause] for cause in CAUSES}
            for day, totals in sorted(timeline.items())
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ledger", type=Path)
    parser.add_argument("--clarification-dir", type=Path, help="trusted #60 Lean inputs")
    args = parser.parse_args()
    try:
        cases = json.loads(args.ledger.read_bytes(), object_pairs_hook=unique)
        json.dumps(cases, allow_nan=False)
        report = audit(cases, args.clarification_dir)
        sys.stdout.buffer.write(encoded(report))
    except (OSError, ValueError, TypeError, subprocess.TimeoutExpired) as exc:
        print(f"grading audit failed: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
