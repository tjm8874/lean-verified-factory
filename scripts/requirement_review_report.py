"""Join independently sealed semantic judgements to trusted machine evidence."""

from collections import Counter

from requirement_data import digest, encoded, exact, require
from requirement_review import DOMAINS, LABELS, POLICY, RATINGS, sha

COMPARABLE = ("equal", "weaker", "stronger")
FORMAL = (*COMPARABLE, "mixed", "changed_unresolved", "incompatible", "inconclusive")
DIRECTIONS = {
    "equal": ("proved_absent", "proved_absent"),
    "weaker": ("proved_present", "proved_absent"),
    "stronger": ("proved_absent", "proved_present"),
    "mixed": ("proved_present", "proved_present"),
}


def machine_label(report, pair, rule, bounds):
    rows = report[pair]
    if rows is None:
        return "not_checked"
    require(
        type(rows) is list and len({r["id"] for r in rows}) == len(rows),
        "duplicate machine result",
    )
    matches = [r for r in rows if r["id"] == rule]
    if not matches:
        return "not_checked"
    row = matches[0]
    label = row["classification"]
    require(label in FORMAL, "unknown machine result")
    if label != "incompatible":
        require(encoded(row["bounds"]) == encoded(bounds), "comparison domain changed")
    if label in DIRECTIONS:
        require(sha(report["proof_sha256"]), "missing proof file")
        for direction, expected in zip(
            ("added", "removed"), DIRECTIONS[label], strict=True
        ):
            mode = "found" if expected == "proved_present" else "no"
            name = f"{pair}_{rule}_{mode}_{direction}"
            require(
                row["directions"][direction] == expected
                and row["proofs"][direction] == name
                and type(report["proof_axioms"][name]) is list
                and set(report["proof_axioms"][name])
                <= {"propext", "Classical.choice", "Quot.sound"},
                "inconsistent machine evidence",
            )
    return label


def comparison(case, report):
    if report is None:
        return "not_checked", "not_checked"
    trace = report["trace"]
    options = case["comparison"]
    require(
        report["schema"] == "factory.delta.v1"
        and options is not None
        and report["allow_result"] == options["allow_result"]
        and trace["candidate"]["glossary_sha256"] == options["glossary_sha256"]
        and trace["candidate"]["source_sha256"] == case["source_sha256"]
        and trace["basis_sha256"] == case["basis_sha256"],
        "different candidate or baseline",
    )
    rule = case["rule"]
    previous = machine_label(report, "previous_delta", rule, options["bounds"])
    if trace["basis_sha256"] is None:
        require(report["formal_delta"] is None, "unbound reference")
        return "not_checked", previous
    require(
        digest(encoded(trace["basis"])) == trace["basis_sha256"], "reference changed"
    )
    role = trace["basis"]["rules"][rule][case["unit"]]
    require(role in ("caller", "predicate"), "unit role")
    return (
        "caller_pending"
        if role == "caller"
        else machine_label(report, "formal_delta", rule, options["bounds"])
    ), previous


def attribution(case, report, formal):
    """Only a one-to-one predicate link supports a unit-level comparison."""
    if formal in ("not_checked", "caller_pending"):
        return formal
    rules = report["trace"]["basis"]["rules"]
    predicates = {
        uid for uid, role in rules[case["rule"]].items() if role == "predicate"
    }
    linked = {rid for rid, links in rules.items() if case["unit"] in links}
    if predicates == {case["unit"]} and linked == {case["rule"]}:
        return "unit"
    return "rule_only"


def score(study, labels, machine=None, prior=None):
    cases = {case["id"]: case for case in study["cases"]}
    require(
        set(cases) == set(labels) and set(labels.values()) <= set(RATINGS),
        "incomplete ratings",
    )
    reports = {}
    if machine is not None:
        exact(machine, "schema results")
        reports = machine["results"]
        require(
            machine["schema"] == "factory.machine.v1"
            and type(reports) is dict
            and set(reports) <= set(cases),
            "unknown machine input",
        )
    before = {}
    if prior is not None:
        require(
            prior["schema"] == "factory.review.report.v1"
            and prior["mode"] == study["mode"]
            and type(prior["cases"]) is dict,
            "invalid prior report",
        )
        before = prior["cases"]
    rows = {}
    for key, case in cases.items():
        formal, previous = comparison(case, reports.get(key))
        scope = attribution(case, reports.get(key), formal)
        same = {field: case[field] for field in ("domain", "family", "unit", "rule")}
        status = "no_prior" if prior is None else "new"
        previous_label = None
        if key in before:
            old = before[key]
            require(
                all(old[k] == v for k, v in same.items())
                and old["semantic_review"] in RATINGS,
                "case ID reused",
            )
            previous_label = old["semantic_review"]
            status = "unchanged" if previous_label == labels[key] else "changed"
        comparable = (
            scope == "unit" and formal in COMPARABLE and labels[key] in COMPARABLE
        )
        rows[key] = {
            **same,
            "source_sha256": case["source_sha256"],
            "semantic_review": labels[key],
            "gold": case["gold"],
            "formal_delta": formal,
            "machine_scope": scope,
            "previous_delta": previous,
            "review_change": status,
            "prior_rating": previous_label,
            "machine_agrees": formal == labels[key] if comparable else None,
        }
    confusion = Counter((r["gold"], r["semantic_review"]) for r in rows.values())
    correct = sum(confusion[k, k] for k in LABELS)
    threshold = correct >= POLICY["minimum_correct"] and all(
        confusion[k, k] >= POLICY[k + "_minimum"] for k in ("weaker", "stronger")
    )
    summary = {
        "mode": study["mode"],
        "report_only": True,
        "total": len(rows),
        "correct": correct,
        "threshold_met": threshold if study["mode"] == "heldout" else None,
        "pending": sum(label == "pending" for label in labels.values()),
        "false_alarms_on_equal": sum(
            confusion["equal", k] for k in ("weaker", "stronger", "unrelated")
        ),
        "confusion": {g: {r: confusion[g, r] for r in RATINGS} for g in LABELS},
        "by_domain": {
            d: {
                "total": sum(r["domain"] == d for r in rows.values()),
                "correct": sum(
                    r["domain"] == d and r["gold"] == r["semantic_review"]
                    for r in rows.values()
                ),
            }
            for d in DOMAINS
        },
        "machine": dict(
            Counter(
                "rule_only" if r["machine_scope"] == "rule_only" else r["formal_delta"]
                for r in rows.values()
            )
        ),
        "machine_disagreements": sum(
            r["machine_agrees"] is False for r in rows.values()
        ),
        "machine_comparable": sum(
            r["machine_agrees"] is not None for r in rows.values()
        ),
        "previous_delta": dict(Counter(r["previous_delta"] for r in rows.values())),
        "review_change": dict(Counter(r["review_change"] for r in rows.values())),
        "removed": len(set(before) - set(rows)),
    }
    return {
        "schema": "factory.review.report.v1",
        "mode": study["mode"],
        "policy": POLICY,
        "summary": summary,
        "cases": rows,
    }
