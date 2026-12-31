"""Advisory diagnosis and offline response audit. Never authorizes edits."""

import re
from collections import Counter, defaultdict

from requirement_data import require

ROUTES = {
    "non_terminating": "human_review",
    "counterexample": "human_review",
    "unverified_numeric": "human_review",
    "decomposition": "review_subtree",
    "missing_premise": "retrieve_premises",
    "unknown": "bounded_retry",
}


def exhausted(log):
    return bool(re.search(r"maximum number of heartbeats|heartbeat limit exceeded|"
                          r"deterministic timeout|wall clock timeout", log, re.I))


def classify(row):
    if exhausted(row.get("evidence") or ""):
        return "non_terminating"
    # A failure to prove something is never by itself evidence of falsity.
    lines = (row.get("evidence") or "").splitlines()
    goal = row.get("goal") or ""
    if row.get("witness") and row.get("proof_sha256"):
        return "counterexample"
    closed = re.fullmatch(r"([0-9]{1,18}) (=|≤|<) ([0-9]{1,18})", goal)
    if closed and lines == ["unsolved goals", "⊢ " + goal]:
        # Pretty-printing can erase the distinction between Nat, UInt, Fin and BitVec.
        return "unverified_numeric"
    # Restrict contradictions to one named case, one Nat variable and a
    # mutually exclusive pair. Do not combine facts from sibling goals.
    if sum(line.startswith("case ") for line in lines) == 1 and goal and "\n" not in goal and lines[0] == "unsolved goals":
        facts = set()
        for line in lines:
            match = re.fullmatch(r"\w+ : (\w+) (<|≥) (\d+)", line)
            if match:
                var, op, bound = match.groups()
                if f"{var} : Nat" in lines:
                    facts.add((var, op, bound))
        if any((var, "≥", bound) in facts for var, op, bound in facts if op == "<"):
            return "decomposition"
    if row["kind"] == "MISSING_GUARD_HYP":
        return "missing_premise"
    return "unknown"


def recommendation(row):
    cause = classify(row)
    return dict(cause=cause, response=ROUTES[cause],
                retry_limit=1 if cause == "unknown" else 0)


def process_report(records):
    outcomes, causes, responses = Counter(), Counter(), defaultdict(Counter)
    stages = {key: [0, 0] for key in ("tools", "subgoals", "proof")}
    rows, seen = [], set()
    strata = defaultdict(lambda: defaultdict(Counter))
    for event in records:
        task = event["task"]
        require(event["type"] == "PROOF_OUTCOME" and isinstance(task, str)
                and task and task not in seen, "invalid or repeated task")
        seen.add(task)
        passed, assisted = event["passed"], event["assisted"]
        require(type(passed) is bool and type(assisted) is bool, "missing outcome evidence")
        status = ("assisted_recovery_closed" if assisted else "autonomous_closed") if passed else "bottleneck_halted"
        if not passed:
            require(isinstance(event["blocked_by"], str) and event["blocked_by"], "missing blocker")
        else:
            require(event.get("blocked_by") is None, "closed task cannot be blocked")
        outcomes[status] += 1
        for stage in stages:
            good, total = (int(passed), 1) if stage == "proof" else event[stage]
            require(type(good) is int and type(total) is int and 0 <= good <= total, "invalid counts")
            stages[stage][0] += good
            stages[stage][1] += total
        row = dict(task=task, outcome=status, blocked_by=None if passed else event["blocked_by"])
        if event["finding"] is not None:
            route = recommendation(event["finding"])
            response = event["response"]
            attempts = event["retries"]
            require(isinstance(response, str) and response and type(attempts) is int and attempts >= 0,
                    "missing response")
            row.update(route=route, observed=response, retries=attempts,
                       warning=response != route["response"] or attempts > route["retry_limit"])
            causes[route["cause"]] += 1
            responses[response]["closed" if passed else "halted"] += 1
        else:
            require(event.get("response") is None and event.get("retries", 0) == 0,
                    "unattributed response")
        kind, model = event.get("task_kind", "unspecified"), event.get("model", "unspecified")
        require(kind in ("constructive_def_thm", "declarative_proof", "repair", "unspecified")
                and isinstance(model, str) and model.strip(), "bad proof stratum")
        violated = event.get("instruction_violation")
        require("instruction_violation" not in event or type(violated) is bool, "bad compliance record")
        bucket = strata[model][kind]
        bucket.update(tasks=1, passed=int(passed), evaluated=int(violated is not None),
                      violations=int(violated is True))
        rows.append(row)
    require(rows, "empty study")
    n = sum(causes.values())
    by_kind = {model: {kind: dict(b, success_rate=b["passed"]/b["tasks"],
                violation_rate=b["violations"]/b["evaluated"] if b["evaluated"] else None)
                for kind, b in sorted(groups.items())} for model, groups in sorted(strata.items())}
    return dict(tasks=rows, by_model_task_kind=by_kind, outcomes=dict(outcomes), causes=dict(causes),
                by_response={k: dict(v) for k, v in responses.items()},
                warning_count=sum(bool(r.get("warning")) for r in rows),
                unknown_fraction=causes["unknown"] / n if n else None,
                review_taxonomy=causes["unknown"] * 2 > n,
                scores={k: good / total if total else None for k, (good, total) in stages.items()})
