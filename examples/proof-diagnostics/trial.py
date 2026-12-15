#!/usr/bin/env python3
"""Controlled public exercises only. Build trusted copies in scratch space, never patch a project."""

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
from check_lean_axioms import STANDARD_AXIOMS, audit_lean_dir, run_env_axiom_audit
from check_theorem_locks import parse_theorems, statement_sha256
from proof_diagnostics import diagnose, messages
from requirement_data import (
    decode,
    digest,
    encoded,
    exact,
    pinned_json,
    read_json,
    require,
    write_new,
)

TOOLCHAIN = "leanprover/lean4:v4.36.0"
MODEL = "codex-inherited-same-parent"
PROJECT = b'name = "Trial"\nversion = "0.1.0"\ndefaultTargets = ["Trial"]\n[[lean_lib]]\nname = "Trial"\n'


def build(root, text, expected=""):
    write_new(root / "lean-toolchain", (TOOLCHAIN + "\n").encode())
    write_new(root / "lakefile.toml", PROJECT)
    write_new(
        root / "Trial.lean", (text + "\n" + expected if expected else text).encode()
    )
    if audit_lean_dir(root, set())["status"] != "PASS":
        return False, "forbidden placeholder or axiom"
    result = subprocess.run(
        ["lake", "build"],
        cwd=root,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=120,
        text=True,
        check=False,
    )
    log = "\n".join(
        f"error: {name}:{line}:{col}: " + "\n".join(parts)
        for name, line, col, parts in messages(result.stdout)
    )
    if result.returncode:
        require(log, "tool failure without source diagnostics")
        return False, log
    audit = run_env_axiom_audit(root, ["Trial"])
    if audit["status"] != "PASS":
        require(audit["findings"] and all(f["rule"] == "env_unapproved_axiom"
                                          for f in audit["findings"]), "axiom audit unavailable")
        return False, "axiom audit failed"
    return True, ""


def local_check(before, after, span, statement):
    """Prefix and suffix must be untouched, and reparsing must yield the same RHS boundary."""
    a, b = span["start"], span["end"]
    old, new = before.encode(), after.encode()
    require(
        0 < a < b < len(old) and digest(old[a:b]) == span["sha256"], "invalid boundary"
    )
    size = len(new) - len(old)
    require(
        b + size > a and new[:a] == old[:a] and new[b + size :] == old[b:],
        "outside edit range",
    )
    parsed = parse_theorems({"Trial.lean": after})["Trial.lean"]
    require(
        len(parsed) == 1 and statement_sha256(parsed[0]["signature"]) == statement,
        "changed declaration",
    )
    require(
        {"start": a, "end": b + size} in parsed[0]["edit"]["haves"],
        "changed have boundary",
    )


def grade(exercise, task, candidate):
    for field in ("source", "expected", "reference"):
        require(digest(exercise[field].encode()) == task[field + "_sha256"], "exercise drift")
    try:
        local_check(exercise["source"], candidate, task["span"], task["statement_sha256"])
    except ValueError as exc:
        if str(exc) not in ("outside edit range", "changed declaration", "changed have boundary"):
            raise
        return False, str(exc)
    with tempfile.TemporaryDirectory() as temp:
        return build(Path(temp), candidate, exercise["expected"])


def prepare(folder):
    folder.mkdir(mode=0o700)
    raw = (HERE / "tasks.json").read_bytes()
    exercises = decode(raw)
    plan = {
        "schema": "factory.repair-study.v1",
        "model": MODEL,
        "toolchain": TOOLCHAIN,
        "max_attempts": 3,
        "primary": "repair_turns",
        "tasks_sha256": digest(raw),
        "axioms": sorted(STANDARD_AXIOMS),
        "tasks": [],
    }
    references = parse_theorems({e["id"]: e["reference"] for e in exercises})
    for actor in ("A", "B"):
        (folder / actor).mkdir(mode=0o700)
    for i, exercise in enumerate(exercises):
        key, source = exercise["id"], exercise["source"]
        (ref,) = references[key]
        statement = statement_sha256(ref["signature"])
        lock = {
            "locks": [
                {
                    "file": "Trial.lean",
                    "theorem": ref["name"],
                    "statement_sha256": statement,
                }
            ]
        }
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            passed, log = build(root, source)
            require(not passed, "exercise must fail before repair")
            (row,) = diagnose(root, log, 1, lock)["findings"]
        require(
            row["kind"] == exercise["kind"] and row["editable"]["scope"] == "have_rhs",
            "unexpected diagnosis",
        )
        task = {
            "id": key,
            "control_actor": "A" if i % 4 in (0, 3) else "B",
            "source_sha256": digest(source.encode()),
            "expected_sha256": digest(exercise["expected"].encode()),
            "reference_sha256": digest(exercise["reference"].encode()),
            "statement_sha256": statement,
            "log_sha256": digest(log.encode()),
            "diagnostic_sha256": digest(encoded(row)),
            "span": row["editable"],
        }
        require(grade(exercise, task, exercise["reference"])[0], "reference failed")
        plan["tasks"].append(task)
        for actor in ("A", "B"):
            out = folder / actor / key
            out.mkdir(mode=0o700)
            write_new(out / "Trial.lean", source.encode())
            write_new(out / "build.log", log.encode())
            if actor != task["control_actor"]:
                write_new(out / "diagnostic.json", encoded(row))
        print(key, row["kind"], "RED -> GREEN", flush=True)
    raw_plan = encoded(plan)
    write_new(folder / "plan.json", raw_plan)
    print("PLAN_SHA256", digest(raw_plan))


def submit(folder, pin, actor, key):
    plan = pinned_json(folder / "plan.json", pin)
    require(plan["axioms"] == sorted(STANDARD_AXIOMS) and plan["toolchain"] == TOOLCHAIN
            and os.environ.get("ELAN_TOOLCHAIN") == TOOLCHAIN, "audit drift")
    tasks = {t["id"]: t for t in plan["tasks"]}
    exercise = {
        e["id"]: e for e in pinned_json(HERE / "tasks.json", plan["tasks_sha256"])
    }[key]
    task = tasks[key]
    current = folder / actor / key
    arm = "control" if actor == task["control_actor"] else "diagnosed"
    for name, field in (
        ("Trial.lean", "source_sha256"),
        ("build.log", "log_sha256"),
        ("diagnostic.json", "diagnostic_sha256"),
    ):
        if name == "diagnostic.json" and arm == "control":
            require(not (current / name).exists(), "control contamination")
        else:
            require(
                digest((current / name).read_bytes()) == task[field], "changed material"
            )
    event = {
        "actor": actor,
        "arm": arm,
        "task": key,
        "model": plan["model"],
        "plan_sha256": pin,
    }
    recorded = sorted(current.glob("turn-*.json"))
    n = len(recorded) + 1
    require(
        n <= plan["max_attempts"] and not any(read_json(p)["passed"] for p in recorded),
        "task closed",
    )
    submission = decode(sys.stdin.buffer.read())
    whole = "whole" in submission
    if whole:
        exact(submission, "whole")
        candidate = submission["whole"]
    else:
        exact(submission, "old new")
        old = submission["old"]
        require(old and exercise["source"].count(old) == 1, "ambiguous edit")
        candidate = exercise["source"].replace(old, submission["new"], 1)
    passed, feedback = grade(exercise, task, candidate)
    result = dict(
        event,
        type="REPAIR_ATTEMPT",
        turn=n,
        passed=passed,
        full_regeneration=whole,
        candidate_sha256=digest(candidate.encode()),
    )
    write_new(current / f"candidate-{n}.lean", candidate.encode())
    write_new(current / f"turn-{n}.json", encoded(result))
    print(
        key,
        n,
        "PASS" if passed else "CUTOFF" if n == plan["max_attempts"] else "RETRY",
        feedback,
    )


def collect(folder, pin, output):
    plan = pinned_json(folder / "plan.json", pin)
    require(plan["axioms"] == sorted(STANDARD_AXIOMS) and plan["toolchain"] == TOOLCHAIN
            and os.environ.get("ELAN_TOOLCHAIN") == TOOLCHAIN, "audit drift")
    exercises = {
        e["id"]: e for e in pinned_json(HERE / "tasks.json", plan["tasks_sha256"])
    }
    events = []
    for task in plan["tasks"]:
        key = task["id"]
        for actor in ("A", "B"):
            path = folder / actor / key
            arm = "control" if actor == task["control_actor"] else "diagnosed"
            base = {
                "task": key,
                "arm": arm,
                "actor": actor,
                "plan_sha256": pin,
                "model": plan["model"],
            }
            events.append(
                dict(base, type="REPAIR_START", source_sha256=task["source_sha256"])
            )
            files = sorted(path.glob("turn-*.json"))
            require([f.name for f in files] == [f"turn-{i+1}.json" for i in range(len(files))],
                    "missing turn")
            attempts = [read_json(f) for f in files]
            require(
                attempts
                and (attempts[-1]["passed"] or len(attempts) == plan["max_attempts"]),
                "incomplete trial",
            )
            require(len(attempts) <= plan["max_attempts"], "too many attempts")
            for index, event in enumerate(attempts, 1):
                require(type(event["turn"]) is int and event["turn"] == index
                        and all(event[k] == v for k, v in base.items())
                        and event["type"] == "REPAIR_ATTEMPT", "attempt order or identity")
                candidate = (path / f"candidate-{event['turn']}.lean").read_bytes()
                require(
                    digest(candidate) == event["candidate_sha256"], "candidate changed"
                )
                passed, _ = grade(exercises[key], task, candidate.decode())
                require(passed is event["passed"], "recorded outcome not reproduced")
                require(not passed or index == len(attempts), "attempt after success")
                events.append(event)
            events.append(
                dict(
                    base,
                    type="REPAIR_SUCCESS"
                    if attempts[-1]["passed"]
                    else "REPAIR_CUTOFF",
                )
            )
    write_new(output, b"".join(map(encoded, events)))


def replay(folder, pin):
    """Reconstruct the published trial from the archived RHS terms, without an agent."""
    from check_lean_spec_faithfulness import lint_lean_dir
    from repair_metrics import evaluate

    plan = pinned_json(HERE / "plan.json", pin)
    metrics = evaluate(HERE / "events.jsonl", HERE / "plan.json", pin)
    require(
        plan["axioms"] == sorted(STANDARD_AXIOMS) and plan["toolchain"] == TOOLCHAIN,
        "audit drift",
    )
    exercises = pinned_json(HERE / "tasks.json", plan["tasks_sha256"])
    candidates = read_json(HERE / "candidates.json")
    references, blocks, locks = {}, [], []
    for exercise, task in zip(exercises, plan["tasks"], strict=True):
        key = task["id"]
        require(key == exercise["id"], "task order changed")
        for field in ("source", "expected", "reference"):
            require(
                digest(exercise[field].encode()) == task[field + "_sha256"],
                "changed exercise",
            )
        span = task["span"]
        original = exercise["source"].encode()
        result = (
            original[: span["start"]]
            + candidates[key].encode()
            + original[span["end"] :]
        )
        for run in metrics["tasks"][key].values():
            require(
                run["result"] == "success"
                and len(run["attempts"]) == 1
                and run["attempts"][0]["candidate_sha256"] == digest(result),
                "archive does not match both accepted submissions",
            )
        local_check(exercise["source"], result.decode(), span, task["statement_sha256"])
        references[key] = exercise["reference"]
        blocks.append(
            result.decode().removeprefix("import Std\n\n") + "\n" + exercise["expected"]
        )

    for key, declarations in parse_theorems(references).items():
        (decl,) = declarations
        sha = statement_sha256(decl["signature"])
        require(
            sha == next(t["statement_sha256"] for t in plan["tasks"] if t["id"] == key),
            "reference drift",
        )
        locks.append(
            {"file": "Repairs.lean", "theorem": decl["name"], "statement_sha256": sha}
        )
    raw = "import Std\n\n" + "\n".join(blocks)
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        write_new(tmp / "Repairs.lean", raw.encode())
        findings = lint_lean_dir(tmp)["findings"]
        require(
            [(x["theorem"], x["rule"]) for x in findings]
            == [("capDiff", "unguarded_nat_sub")],
            "unexpected findings on unannotated exercise archive",
        )
    # Only this extra release fixture receives the documented, line-specific explanation.
    # The exercise, submitted proof, comparison scores and proposition hashes stay fixed.
    header = "theorem capDiff (n cap : Nat) (h : n < cap) : n - cap = 0 := by"
    require(raw.count(header) == 1, "unexpected saturation example")
    module = raw.replace(
        header,
        header
        + " -- allow-unguarded: T05 explicitly proves Nat.sub saturates at zero when n < cap.",
    )
    folder.mkdir(mode=0o700)
    write_new(folder / "Repairs.lean", module.encode())
    write_new(folder / "lean-toolchain", (TOOLCHAIN + "\n").encode())
    write_new(folder / "lakefile.toml", PROJECT.replace(b"Trial", b"Repairs"))
    write_new(
        folder / "locks.json",
        encoded({"schema_version": "theorem_locks.v1", "locks": locks}),
    )
    print(
        "Verified all 16 archived results. Raw T05 intentionally tests Nat.sub saturation. See the line-specific note in Repairs.lean."
    )


if __name__ == "__main__":
    os.environ["ELAN_TOOLCHAIN"] = TOOLCHAIN
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for verb in ("prepare", "submit", "collect", "replay"):
        p = sub.add_parser(verb)
        p.add_argument("folder", type=Path)
        if verb != "prepare":
            p.add_argument("pin")
        if verb == "submit":
            p.add_argument("actor", choices=("A", "B"))
            p.add_argument("key", metavar="task")
        if verb == "collect":
            p.add_argument("output", type=Path)
    args = vars(parser.parse_args())
    command = args.pop("command")
    {"prepare": prepare, "submit": submit, "collect": collect, "replay": replay}[
        command
    ](**args)
