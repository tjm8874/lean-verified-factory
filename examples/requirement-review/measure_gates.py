"""Measure the five gates on pinned release trees, without changing either gate runner."""

import argparse
import json
import os
import platform
import re
import shlex
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OLD = "e8be67a6235deeeaea0cda92c017d469b7e93c95"  # v0.15.0
NEW = "fa866565ee0727ce3fd79b7198e454e7c90f34a0"  # v0.18.0
LEAN = "leanprover/lean4:v4.36.0"
PINS = {
    "Design.lean": "430c2c80bddff1774ae3f2985ddbe1942be81e7c209bdbc1dd1ebc9020a207ae",
    "Study.lean": "c9b02d0c0a7c00a203236933876b44a39b28a903fea239e9d5012940ea9b5468",
    "ApprovalAcl.lean": "b1176e156f56293cefd814805991f363fd3168bbe10e015a48bb895342b08b08",
    "BudgetLedger.lean": "afa97cff8a8b3fd4965013785f94f62dbfd4c24bb8529cc04b043cbdb7819ef9",
    "LoopGuards.lean": "4fcdc974ead29710b6ebcf2e57bcdea34098a347bbba795b06d7dc627f59f661",
}
# Filtering out A or C leaves three ABBA blocks against the same treatment B.
BLOCKS = (("original", "ACBBCA"), ("comment", "CABBAC"), ("equivalent", "ACBBCA"))
PHASES = ("first", "rerun")


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args], text=True, timeout=60
    ).strip()


def clean(repo, revision):
    if git(repo, "rev-parse", "HEAD") != revision or git(repo, "status", "--porcelain"):
        raise ValueError("Unexpected checkout state")


def fixtures(inputs):
    files = {
        "Design.lean": ROOT / "examples/lean-design/retry/Design.lean",
        "Study.lean": ROOT / "examples/spec-delta/Study.lean",
        **{
            n: inputs / n
            for n in ("ApprovalAcl.lean", "BudgetLedger.lean", "LoopGuards.lean")
        },
    }
    data = {n: path.read_bytes() for n, path in files.items()}
    if {n: sha256(buf).hexdigest() for n, buf in data.items()} != PINS:
        raise ValueError("Public source digest mismatch")
    return data


def prepare_spec(spec, data, change):
    spec.mkdir()
    text = data["Design.lean"].decode()
    variants = {
        "original": text,
        "comment": text.replace("-- R01", "-- R01\n-- Public retry rule"),
        "equivalent": text.replace("retried < 3", "retried ≤ 2"),
        "weaker": text.replace("retried < 3", "retried < 4"),
    }
    if len(set(variants.values())) != 4:
        raise ValueError("Missing control")
    (spec / "Design.lean").write_text(variants[change])
    # The original retryNoTemporary proof relies on a syntactic match with "< 3".
    # Normalize the Nat boundary on both sides, for every arm. No statement changes.
    step = b"simp [retry, FactoryRules.canRetry, noFlag]"
    if data["Study.lean"].count(step) != 1:
        raise ValueError("Unrecognized proof step")
    (spec / "Study.lean").write_bytes(
        data["Study.lean"].replace(
            step, b"simp [retry, FactoryRules.canRetry, noFlag, Nat.lt_succ_iff]"
        )
    )
    for file in ("ApprovalAcl.lean", "BudgetLedger.lean"):
        (spec / file).write_bytes(data[file])
    (spec / "lean-toolchain").write_text(LEAN + "\n")
    (spec / "lakefile.toml").write_text(
        'name = "evaluation"\ndefaultTargets = ["Study"]\n[[lean_lib]]\n'
        'name = "Study"\nroots = ["Study", "Design", "ApprovalAcl", "BudgetLedger"]\n'
    )
    return sha256((spec / "Design.lean").read_bytes()).hexdigest()


def gate_evidence(log, arm):
    required = [
        "Build completed successfully",
        "LEAN AXIOM AUDIT PASS (4 files, 466 declarations, 0 violations)",
        "SPEC FAITHFULNESS PASS",
        "IMMUTABLE CORE PASS",
        "GUARD MUTATION PASS (3/3 killed, 0 survived)",
        "ABBA PASS:",
        "HYGIENE PASS",
        "ALL CONFIGURED GATES PASSED.",
    ]
    if arm == "A":
        required.extend(["Ran 135 tests in ", "\nOK\n"])
    else:
        required.extend(
            [
                "Factory suite ran 169/169 tests in ",
                "FULL SUITE PASS",
                "ENV CHECK PASS: 98 theorems",
            ]
        )
    return (
        all(marker in log for marker in required)
        and re.findall(r"^=== \[Gate (\d)\]", log, re.MULTILINE) == list("12345")
        and not re.search(r"skipped=|\bskipping\b|\.\.\. skipped\b", log, re.IGNORECASE)
    )


def run(repo, cmd, env, log):
    start = time.monotonic_ns()
    with log.open("x") as target:
        code = subprocess.run(
            cmd,
            cwd=repo,
            env=env,
            stdout=target,
            stderr=subprocess.STDOUT,
            timeout=600,
            check=False,
        ).returncode
    return code, time.monotonic_ns() - start


def trial(repo, audit, spec, loops, arm, dest, phase, change, position, source):
    revision = OLD if arm == "A" else NEW
    clean(repo, revision)
    clean(audit, NEW)
    name = f"{position:02d}-{arm}-{phase}"
    env = {
        k: os.environ[k]
        for k in ("HOME", "PATH", "USER", "LANG", "TMPDIR", "ELAN_HOME")
        if k in os.environ
    }
    path_cmd = shlex.join([sys.executable, "-B", str(HERE / "timing_paths.py")])
    env.update(
        LEAN_SPEC_DIR=str(spec),
        GUARD_MUTATION_CATALOG="templates/guards.toml",
        HYGIENE_ROOT=".",
        PYTHONDONTWRITEBYTECODE="1",
        FACTORY_LOOPGUARDS=str(loops),
        LEAN_ENV_SPEC_AUDIT="0" if arm == "A" else "1",
        DIFF_TEST_CMD=(
            "python3 -m unittest discover -s tests -v"
            if arm == "A"
            else "python3 -B scripts/run_factory_tests.py --jobs 4"
        ),
        ABBA_CMD_A=path_cmd + " baseline",
        ABBA_CMD_B=path_cmd + " compiled",
    )
    log = dest / (name + ".log")
    control = dest / (name + "-report.log")
    start = time.monotonic_ns()
    with ThreadPoolExecutor(max_workers=2) as pool:
        gate = pool.submit(run, repo, ["./scripts/check_all_gates.sh"], env, log)
        if arm == "B":
            shadow = pool.submit(
                run,
                audit,
                [
                    sys.executable,
                    "-B",
                    HERE / "timing_control.py",
                    spec / "Design.lean",
                    "equal",
                ],
                env,
                control,
            )
        rc, gate_ns = gate.result()
        report_rc, report_ns = shadow.result() if arm == "B" else (None, None)
    elapsed = time.monotonic_ns() - start
    clean(repo, revision)
    clean(audit, NEW)
    if sha256((spec / "Design.lean").read_bytes()).hexdigest() != source:
        raise ValueError("Control changed during execution")
    passed = rc == 0 and gate_evidence(log.read_text(), arm)
    classification = None
    if arm == "B":
        raw = control.read_text().strip()
        classification = (
            raw
            if report_rc == 0 and raw in ("equal", "weaker", "stronger", "mixed")
            else "error"
        )
    row = {
        "position": position,
        "change": change,
        "phase": phase,
        "arm": arm,
        "source": source,
        "total_ns": elapsed,
        "gates_ns": gate_ns,
        "report_ns": report_ns,
        "gates_ok": passed,
        "gate_exit": rc,
        "report_exit": report_rc,
        "report": classification,
    }
    print("SAMPLE", json.dumps(row, sort_keys=True), flush=True)
    if not passed:
        print(log.read_text()[-850:], flush=True)
    return row


def summarize(rows):
    order = [
        (i, change, arm, phase)
        for i, (change, arm) in enumerate(
            ((change, a) for change, block in BLOCKS for a in block), start=1
        )
        for phase in PHASES
    ]
    actual = [(r["position"], r["change"], r["arm"], r["phase"]) for r in rows]
    if actual != order or any(
        type(r["total_ns"]) is not int or r["total_ns"] <= 0 for r in rows
    ):
        raise ValueError("Incomplete or invalid timing series")
    sources = [
        {r["source"] for r in rows if r["change"] == change} for change, _ in BLOCKS
    ]
    if not all(len(s) == 1 for s in sources) or len(set.union(*sources)) != len(BLOCKS):
        raise ValueError("Mismatched or duplicated controls")
    review = [r for r in rows if r["arm"] == "B"]
    errors = sum(
        r["report"] not in ("equal", "weaker", "stronger", "mixed") for r in review
    )
    alarms = sum(r["report"] in ("weaker", "stronger", "mixed") for r in review)
    failures = {
        arm: sum(not r["gates_ok"] for r in rows if r["arm"] == arm) for arm in "ABC"
    }
    valid = not errors and not any(failures.values())
    summary = {
        "gate_failures": failures,
        "report_errors": errors,
        "false_alerts": alarms,
        "normal_reports": len(review),
        "valid": valid,
        "report_only": True,
        "timings": {},
    }
    for phase in PHASES:
        med = {
            arm: median(
                r["total_ns"] for r in rows if r["arm"] == arm and r["phase"] == phase
            )
            for arm in "ACB"
        }

        def against(base, med=med):
            return {
                "percent": round((med["B"] / med[base] - 1) * 100, 3),
                "within_10_percent": 10 * med["B"] <= 11 * med[base] if valid else None,
            }

        summary["timings"][phase] = {
            "median_ns": med,
            "vs_v015": against("A"),
            "vs_v018_without_report": against("C"),
        }
    return summary


def measure(inputs, dest):
    data = fixtures(inputs)
    plan = {
        "schema": "factory.gate-timing.v1",
        "revision": git(ROOT, "rev-parse", "HEAD"),
        "runner": platform.platform(),
        "python": platform.python_version(),
        "lean": LEAN,
        "commits": {"A": OLD, "B": NEW, "C": NEW},
        "blocks": BLOCKS,
        "phases": PHASES,
        "sources": PINS,
        "policy": "report only; compare unrounded phase medians against a 10 percent increase",
        "synthetic_review": True,
        "human_wait_included": False,
    }
    dest.mkdir(exist_ok=False)
    (dest / "plan.json").write_text(json.dumps(plan, indent=2) + "\n")
    print("PLAN", json.dumps(plan, sort_keys=True), flush=True)
    rows = []
    with TemporaryDirectory(prefix="factory-timing-") as folder:
        work = Path(folder)
        loops = work / "LoopGuards.lean"
        loops.write_bytes(data[loops.name])
        repos = {}
        for kind, sha in (("old", OLD), ("new", NEW), ("audit", NEW)):
            repo = work / kind
            git(
                ROOT,
                "clone",
                "-q",
                "--no-hardlinks",
                "--no-checkout",
                str(ROOT),
                str(repo),
            )
            git(repo, "checkout", "-q", "--detach", sha)
            clean(repo, sha)
            repos[kind] = repo
            subprocess.run(
                [sys.executable, "-B", HERE / "timing_paths.py", "verify"],
                cwd=repo,
                check=True,
                timeout=30,
            )
        audit = repos["audit"]
        control = work / "regression"
        prepare_spec(control, data, "weaker")
        outcome = subprocess.check_output(
            [
                sys.executable,
                "-B",
                HERE / "timing_control.py",
                control / "Design.lean",
                "weaker",
            ],
            cwd=audit,
            timeout=600,
            text=True,
        ).strip()
        if outcome != "weaker":
            raise ValueError("Failed to detect a known change")
        print("Positive control: weaker", flush=True)
        pos = 0
        for change, block in BLOCKS:
            for arm in block:
                pos += 1
                spec = work / f"spec-{pos}"
                source = prepare_spec(spec, data, change)
                repo = repos["old" if arm == "A" else "new"]
                for phase in PHASES:
                    if (spec / ".lake").exists() != (phase == "rerun"):
                        raise ValueError("Unexpected project cache state")
                    row = trial(
                        repo, audit, spec, loops, arm, dest, phase, change, pos, source
                    )
                    rows.append(row)
                    with (dest / "samples.jsonl").open("a") as target:
                        print(json.dumps(row), file=target)
    result = summarize(rows)
    (dest / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print("SUMMARY", json.dumps(result, sort_keys=True), flush=True)
    if not result["valid"]:
        raise SystemExit("Failed gates or missing review evidence. No timing decision.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    measure(args.inputs.resolve(), args.output.resolve())
