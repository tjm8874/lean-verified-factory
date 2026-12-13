"""Reproduce the twelve hand-written development cases against a pinned local LeanRein."""

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "tests")]
from go_roundtrip import LEAN, audit_axioms, configure, require, run, sha
from test_audit_loc import AuditTests


def prepare(work, repo, spec):
    configure(offline=True)
    (work / "lean-toolchain").write_text(LEAN + "\n")
    (work / "lakefile.toml").write_text(
        'name = "comparison"\ndefaultTargets = ["Study"]\n'
        '[[lean_lib]]\nname = "Study"\nroots = ["Study", "Design", "ApprovalAcl", "BudgetLedger"]\n'
    )
    (work / "Study.lean").write_bytes((HERE / "Study.lean").read_bytes())
    (work / "Design.lean").write_bytes(
        (ROOT / "examples/lean-design/retry/Design.lean").read_bytes()
    )
    for name in ("ApprovalAcl.lean", "BudgetLedger.lean"):
        data = subprocess.check_output(
            ["git", "show", spec["leanrein"] + ":spec/LeanRein/" + name],
            cwd=repo,
            timeout=60,
        )
        (work / name).write_bytes(data)
    for name in ("ApprovalAcl.lean", "BudgetLedger.lean", "Design.lean"):
        require(sha(work / name) == spec["sources"][name], "source changed: " + name)


def audit(work, expected):
    names = [
        "Study." + n
        for n in [
            *expected,
            "originalFiveAgree",
            "boundedAgreement",
            "booked",
            "sameThreshold",
            "thresholdMonotone",
        ]
    ]
    require(len(set(names)) == 17, "missing proof targets")
    run(work, "lake", "build")
    summary = json.loads(
        run(
            work,
            sys.executable,
            ROOT / "scripts/check_lean_axioms.py",
            work,
            "--env-check",
            "--json",
        )
    )
    count = summary["env_check"]["declarations_checked"]
    require(summary["status"] == "PASS" and count > 0, "empty or failed module audit")
    log = run(
        work,
        "lake",
        "env",
        "lean",
        "--stdin",
        data="import Study\n" + "".join("#print axioms " + n + "\n" for n in names),
    )
    audit_axioms(log, names, ())
    tools = Path(run(work, "lean", "--print-prefix").strip()) / "bin"
    stream = work / "proof.ndjson"
    with stream.open("xb") as f:
        subprocess.run(
            ["lake", "env", tools / "leanexport", "Study", "--", *names],
            cwd=work,
            stdout=f,
            timeout=180,
            check=True,
        )
    check = work / "replay.log"
    run(work, tools / "con-ron", "--verified", "--jobs=2", stream, output=check)
    sizes = re.findall(
        r"^con-ron: accepted ([0-9]+) declarations \(--verified\)$",
        check.read_text(),
        re.MULTILINE,
    )
    require(
        len(sizes) == 1 and int(sizes[0]) >= len(names), "independent replay failed"
    )
    return {
        "theorems": len(names),
        "module_declarations": count,
        "replayed_declarations": int(sizes[0]),
    }


def compare_limits(limits):
    require(
        len(limits) == 9
        and {(x["limits"]["total"], x["limits"]["file"]) for x in limits}
        == {(a, b) for a in (14, 15, 16) for b in (3, 4, 5)},
        "missing limit",
    )
    test = AuditTests()
    try:
        test.setUp()
        for row in limits:
            cfg = row["limits"]
            res = test.count(max_human=cfg["total"], max_file=cfg["file"])
            require(
                res["totals"]["human_audit_loc"] == 15
                and max(x["human_audit_loc"] for x in res["files"].values()) == 4,
                "audit fixture changed",
            )
            require(
                (res["status"] == "PASS") == row["allowed"],
                "Python and Lean limits differ",
            )
    finally:
        test.doCleanups()


def replay(work, repo):
    spec = json.loads((HERE / "expectations.json").read_bytes())
    prepare(work, repo, spec)
    expected = spec["expected"]
    report = audit(work, expected)
    samples = [
        json.loads(line)
        for line in run(
            work, "lake", "env", "lean", "--run", HERE / "ProbeRows.lean"
        ).splitlines()
    ]
    rows = [x for x in samples if "case" in x]
    require(
        len(rows) == len(expected) and {x["case"] for x in rows} == set(expected),
        "incomplete cases",
    )
    for row in rows:
        require(
            row["checked"] > 0 and row["added"] + row["lost"] <= row["checked"],
            "invalid counts",
        )
        for key in ("added", "lost"):
            require(
                bool(row[key]) == (row["first_" + key] is not None), "missing witness"
            )
        # The theorem suite supplies the global claim. Samples alone would not suffice.
        pattern = {
            (True, False): "weaker",
            (False, True): "stronger",
            (True, True): "mixed",
            (False, False): "equal",
        }[(row["added"] > 0, row["lost"] > 0)]
        require(expected[row["case"]] == pattern, "unexpected sample pattern")
        row["expected"] = pattern
    total = sum(x["checked"] for x in rows)
    require(total == 1522, "sample coverage changed")
    compare_limits([x for x in samples if "limits" in x])
    return {
        **report,
        "development_only": True,
        "leanrein": spec["leanrein"],
        "cases": rows,
        "limit_pairs": 9,
        "comparisons": total,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "leanrein", type=Path, help="local checkout with the pinned commit"
    )
    args = parser.parse_args()
    with TemporaryDirectory(prefix="spec-study-") as temp:
        print(json.dumps(replay(Path(temp), args.leanrein.resolve()), indent=2))
