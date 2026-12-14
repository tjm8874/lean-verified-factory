"""Strict paired analysis for bounded repair trials. Never discard an unsuccessful task."""

import re
from collections import Counter

from requirement_data import decode, exact, pinned_json, require

ARMS = ("control", "diagnosed")
COMMON = "type task actor arm model plan_sha256"


def valid_hash(value):
    return isinstance(value, str) and re.fullmatch("[a-f0-9]{64}", value)


def tasks_for(plan):
    require(plan["schema"] == "factory.repair-study.v1", "unsupported plan")
    require(plan["primary"] in ("repair_turns", "regeneration_rate"), "unknown outcome")
    require(
        type(plan["max_attempts"]) is int and plan["max_attempts"] > 0, "invalid limit"
    )
    require(type(plan["model"]) is str and plan["model"].strip(), "missing model")
    require(type(plan["tasks"]) is list and plan["tasks"], "no assigned tasks")
    tasks = {}
    for task in plan["tasks"]:
        key = task["id"]
        require(isinstance(key, str) and key and key not in tasks, "duplicate task")
        require(task["control_actor"] in ("A", "B"), "invalid assignment")
        for k in ("source", "expected", "reference", "statement", "log", "diagnostic"):
            require(valid_hash(task[k + "_sha256"]), "unbound task or condition")
        tasks[key] = task
    actors = Counter(t["control_actor"] for t in tasks.values())
    require(actors["A"] == actors["B"], "unbalanced assignment")
    return tasks


def analyze(plan, pin, events):
    tasks = tasks_for(plan)
    limit = plan["max_attempts"]
    runs = {}
    for event in events:
        key, arm = event["task"], event["arm"]
        require(key in tasks and arm in ARMS, "unknown task or arm")
        task = tasks[key]
        require(
            event["plan_sha256"] == pin and event["model"] == plan["model"],
            "changed plan or model",
        )
        require(
            event["actor"] in ("A", "B")
            and (event["actor"] == task["control_actor"]) == (arm == "control"),
            "wrong actor",
        )
        pair = key, arm
        kind = event["type"]
        if kind == "REPAIR_START":
            exact(event, COMMON + " source_sha256")
            require(
                pair not in runs and event["source_sha256"] == task["source_sha256"],
                "duplicate start or changed source",
            )
            runs[pair] = {"actor": event["actor"], "attempts": [], "result": None}
            continue
        require(
            pair in runs and runs[pair]["result"] is None,
            "missing start or run already closed",
        )
        record = runs[pair]
        attempts = record["attempts"]
        if kind == "REPAIR_ATTEMPT":
            exact(event, COMMON + " turn full_regeneration candidate_sha256 passed")
            require(not attempts or not attempts[-1]["passed"], "retry after success")
            require(
                type(event["turn"]) is int
                and event["turn"] == len(attempts) + 1 <= limit,
                "turn sequence or limit",
            )
            require(
                valid_hash(event["candidate_sha256"])
                and type(event["passed"]) is bool
                and type(event["full_regeneration"]) is bool,
                "invalid candidate record",
            )
            attempts.append(
                {
                    k: event[k]
                    for k in ("candidate_sha256", "passed", "full_regeneration")
                }
            )
        else:
            exact(event, COMMON)
            require(attempts, "no attempts")
            if kind == "REPAIR_SUCCESS":
                require(attempts[-1]["passed"], "unverified success")
                record["result"] = "success"
            else:
                require(
                    kind == "REPAIR_CUTOFF"
                    and len(attempts) == limit
                    and not attempts[-1]["passed"],
                    "invalid event or premature cutoff",
                )
                record["result"] = "cutoff"
    require(
        len(runs) == 2 * len(tasks) and all(r["result"] for r in runs.values()),
        "missing or unfinished task",
    )
    totals = {}
    for arm in ARMS:
        rows = [runs[k, arm] for k in tasks]
        turns = sum(len(r["attempts"]) for r in rows)
        successes = sum(r["result"] == "success" for r in rows)
        regenerated = sum(
            any(a["full_regeneration"] for a in r["attempts"]) for r in rows
        )
        totals[arm] = {
            "started": len(rows),
            "succeeded": successes,
            "cutoff": len(rows) - successes,
            "success_rate": successes / len(rows),
            "turns": turns,
            "repair_turns": turns / len(rows),
            "full_regenerations": regenerated,
            "regeneration_rate": regenerated / len(rows),
        }
    before, after = (totals[a] for a in ARMS)
    primary = plan["primary"]
    ok = after["succeeded"] >= before["succeeded"] and after[primary] <= before[primary]
    return {
        "status": "PASS" if ok else "FAIL",
        "primary": primary,
        "model": plan["model"],
        "max_attempts": limit,
        "plan_sha256": pin,
        "arms": totals,
        "tasks": {k: {arm: runs[k, arm] for arm in ARMS} for k in tasks},
    }


def evaluate(path, plan_path, trusted):
    plan = pinned_json(plan_path, trusted)
    with path.open("rb") as stream:
        return analyze(plan, trusted, (decode(line) for line in stream))
