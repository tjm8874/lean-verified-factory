"""Refer to an independently pinned #31 result without running a supplied proof file."""

import re

from requirement_data import digest, encoded, pinned_json, require
from requirement_review_report import machine_label

PREDICATE = re.compile(r"\bif ([A-Za-z][A-Za-z0-9_]*) (<|≤|<=) ([0-9]+) then\b")


def threshold(before, after, inputs):
    """Exactly one changed simple Nat test. Normalize x ≤ n to x < n+1."""
    for left, right in zip(PREDICATE.finditer(before), PREDICATE.finditer(after)):
        variable = left[1]
        if (
            before[: left.start()] != after[: right.start()]
            or before[left.end() :] != after[right.end() :]
            or variable != right[1]
            or f"({variable} : Nat)" not in before
        ):
            continue
        a, b = (int(m[3]) + (m[2] != "<") for m in (left, right))
        value = inputs.get(variable)
        if type(value) is int and abs(a - b) == 1 and value == min(a, b):
            return {
                "variable": variable,
                "reference_exclusive": a,
                "candidate_exclusive": b,
            }
    return None


def definition(source, label):
    found = re.findall(
        rf"^def {re.escape(label)} ([^\n]+(?:\n  [^\n]+)*)", source, re.MULTILINE
    )
    require(len(found) == 1, "missing or ambiguous generated definition")
    return found[0]


def checked_changes(folder, delta_pin, basis_pin, candidate_sha):
    report = pinned_json(folder / "Delta.json", delta_pin)
    trace = report["trace"]
    require(
        report["schema"] == "factory.delta.v1"
        and report["toolchain"] == "leanprover/lean4:v4.36.0"
        and report["proof_issue"] is None
        and re.fullmatch("true|false|0|[1-9][0-9]{0,8}", report["allow_result"])
        and basis_pin == trace["basis_sha256"] == digest(encoded(trace["basis"]))
        and trace["basis"]["schema"] == "factory.reference.v1"
        and all(
            trace["basis"][k] == trace["formal_delta"][k]
            for k in ("source_sha256", "glossary_sha256")
        )
        and candidate_sha
        == trace["candidate"]["source_sha256"]
        == digest((folder / "Design.lean").read_bytes()),
        "wrong approved basis or candidate",
    )
    raw = (folder / "Delta.lean").read_bytes()
    require(digest(raw) == report["proof_sha256"], "proof digest mismatch")
    source = raw.decode()
    rows = report["formal_delta"]
    require(
        type(rows) is list
        and rows
        and {r["id"] for r in rows} == set(trace["basis"]["rules"]),
        "missing or unbound formal comparison",
    )
    results = []
    for row in rows:
        rule = row["id"]
        require(re.fullmatch("R[0-9]{2,8}", rule), "invalid rule identifier")
        label = machine_label(report, "formal_delta", rule, row.get("bounds"))
        require(
            label in ("equal", "weaker", "stronger", "mixed"), "incomplete comparison"
        )
        for direction in ("added", "removed"):
            name = row["proofs"][direction]
            require(
                len(re.findall(rf"^theorem {name} ", source, re.MULTILINE)) == 1,
                "missing or ambiguous proof",
            )
        if label == "equal":
            continue
        prefix = "formal_delta_" + rule
        before = definition(source, "A_" + prefix)
        after = definition(source, "B_" + prefix)
        for direction in ("added", "removed"):
            if row["directions"][direction] != "proved_present":
                continue
            name = row["proofs"][direction]
            example = row["observations"][direction]
            theorem = re.findall(
                rf"^theorem {name} : (.+) := by decide$", source, re.MULTILINE
            )
            require(len(theorem) == 1, "witness theorem missing")
            inputs = example["inputs"]
            # The #31 generator prefixes unused binders with an underscore.
            binders = re.findall(
                r"\(_?([A-Za-z][A-Za-z0-9_]*) : (Nat|Bool)\)", before.split(":=", 1)[0]
            )
            require(
                set(inputs) == {key for key, _ in binders}
                and len(binders) == len(inputs)
                and all(
                    (type(inputs[key]) is int and inputs[key] >= 0)
                    if typ == "Nat"
                    else type(inputs[key]) is bool
                    for key, typ in binders
                ),
                "unmatched inputs",
            )
            args = " ".join(str(inputs[key]).lower() for key, _ in binders)
            allow = report["allow_result"]
            a, b = example["reference"], example["candidate"]
            denied = "A" if direction == "added" else "B"
            require(
                a != b
                and (
                    (a != allow and b == allow)
                    if direction == "added"
                    else (a == allow and b != allow)
                )
                and theorem[0].endswith(
                    f"A_{prefix} {args} = {a} ∧ B_{prefix} {args} = {b} ∧ {denied}_{prefix} {args} ≠ {allow}"
                ),
                "witness disagrees with the observation",
            )
            bound = threshold(before, after, inputs)
            line = source[: source.index(f"theorem {name} :")].count("\n") + 1
            results.append(
                {
                    "kind": "BOUNDARY_OFF_BY_ONE"
                    if bound
                    else "VERIFIED_REQUIREMENT_CHANGE",
                    "severity": "human_review",
                    "file": "Delta.lean",
                    "line": line,
                    "column": 0,
                    "declaration": "Delta." + name,
                    "rule": rule,
                    "editable": None,
                    "basis_sha256": basis_pin,
                    "delta_sha256": delta_pin,
                    "proof_sha256": digest(raw),
                    "candidate_sha256": candidate_sha,
                    "direction": direction,
                    "witness": example,
                    "bounds": row["bounds"],
                    "threshold": bound,
                    "evidence": theorem[0],
                    "reason": "自然数の境界が1ずれ、この入力で許可判定が変わります。"
                    if bound
                    else "基準と候補の許可判定が異なる反例があります。",
                    "suggestion": "意図した変更かを人に確認してください。証明を直すだけでは判定の差を解消できません。",
                }
            )
    require(
        type(report["exit_code"]) is int and report["exit_code"] == int(bool(results)),
        "contradictory comparison status",
    )
    return results
