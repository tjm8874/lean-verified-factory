"""Turn previously checked decision trees into auditable Lean inclusion and witness proofs."""

import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import cnl
from cnl import require
from kernel import AXIOMS, lean
from roundtrip import arguments, binders, expression


def conditions(bounds, names):
    terms = []
    for name, values in (bounds or {}).items():
        x = names[name]
        if type(values) is list:
            terms.extend([f"{values[0]} ≤ {x}", f"{x} ≤ {values[1]}"])
        else:
            terms.append("(" + " ∨ ".join(f"{x} = {n}" for n in values["one_of"]) + ")")
    return terms


def definition_binders(spec, rows):
    """Removing a condition may make a parameter unused. Keep its position and type."""
    used = set()
    for atom, _, _ in rows:
        terms = [atom] if atom[0] == "var" else atom[1:]
        used.update(term[1] for term in terms if term[0] == "var")
    return binders(
        {
            "inputs": [
                x if x["name"] in used else dict(x, name="_" + x["name"])
                for x in spec["inputs"]
            ]
        }
    )


def theorem_id(pair, row, direction):
    mode = "found" if direction in row["observations"] else "no"
    return f"{pair}_{row['id']}_{mode}_{direction}"


def program(jobs, allow, witnesses_only):
    chunks = ["import Lean\n\nnamespace Delta"]
    audit = ["#eval show Lean.MetaM Unit from do"]
    names = set()
    for pair, row, left, right in jobs:
        if witnesses_only and not row["observations"]:
            continue
        spec, rows_a = left
        data = spec["inputs"]
        xs = [x["name"] for x in data]
        typ = "Bool" if "true" in spec["outcomes"] else "Nat"
        a, b = (f"{label}_{pair}_{row['id']}" for label in ("A", "B"))
        for name, rules in ((a, rows_a), (b, right[1])):
            chunks.append(
                f"def {name} {definition_binders(spec, rules)} : {typ} :=\n  "
                + expression(rules)
            )
        for direction, old, new in (("added", a, b), ("removed", b, a)):
            proof = theorem_id(pair, row, direction)
            witness = row["observations"].get(direction)
            if witness:
                values = {x: cnl.key(witness["inputs"][x]) for x in xs}
                args = " ".join(values.values())
                clauses = conditions(row["bounds"], values) + [
                    f"{a} {args} = {witness['reference']}",
                    f"{b} {args} = {witness['candidate']}",
                    f"{old} {args} ≠ {allow}",
                ]
                require(
                    witness["candidate" if direction == "added" else "reference"]
                    == allow,
                    "許可の向きが一致しません",
                )
                chunks.append(
                    f"theorem {proof} : " + " ∧ ".join(clauses) + " := by decide"
                )
            elif witnesses_only:
                continue
            else:
                args = arguments(spec)
                # No added permission iff B → A. No removed permission iff A → B.
                clauses = conditions(row["bounds"], {x: x for x in xs}) + [
                    f"{new} {args} = {allow}",
                    f"{old} {args} = {allow}",
                ]
                chunks.append(
                    f"theorem {proof} {binders(spec)} : "
                    + " → ".join(clauses)
                    + f" := by\n  unfold {a} {b}\n  grind"
                )
            names.add(proof)
            audit.append(
                f'  IO.println ("AX {proof} " ++ (Lean.toJson ((← Lean.collectAxioms ``{proof}).map (·.toString))).compress)'
            )
    if not names:
        return None, names
    chunks.extend(["\n".join(audit), "end Delta"])
    return ("\n\n".join(chunks) + "\n").encode(), names


def check_program(source, names):
    with TemporaryDirectory(prefix="factory-delta-") as temp:
        work = Path(temp)
        (work / "Delta.lean").write_bytes(source)
        lines = lean(work, "Delta.lean").splitlines()
    verified = {}
    for line in lines:
        if line.startswith("AX "):
            _, name, raw = line.split(" ", 2)
            uses = json.loads(raw)
            require(
                type(uses) is list and set(uses) <= AXIOMS and name not in verified,
                "証明の公理を確認できません",
            )
            verified[name] = sorted(uses)
    require(set(verified) == names, "検証した定理の一覧が一致しません")
    return verified


def prove(jobs, allow):
    # A failed inclusion never establishes the opposite direction. Concrete
    # witnesses may still be replayable in a separate, complete program.
    for witnesses_only in (False, True):
        source, names = program(jobs, allow, witnesses_only)
        if not names:
            break
        try:
            return (
                source,
                check_program(source, names),
                ("inclusion_unproved" if witnesses_only else None),
            )
        except subprocess.TimeoutExpired:
            return None, {}, "timeout"
        except ValueError as error:
            if not str(error).startswith("Lean failed"):
                raise
    return None, {}, "proof_unavailable" if jobs else "no_comparable_rules"


def classify(pair, row, verified):
    states = {}
    row["proofs"] = {}
    for direction in ("added", "removed"):
        name = theorem_id(pair, row, direction)
        if name not in verified:
            states[direction] = "unknown"
        else:
            row["proofs"][direction] = name
            states[direction] = (
                "proved_present"
                if direction in row["observations"]
                else "proved_absent"
            )
    row["directions"] = states
    present, absent = "proved_present", "proved_absent"
    row["classification"] = {
        (present, present): "mixed",
        (present, absent): "weaker",
        (absent, present): "stronger",
        (absent, absent): "equal",
    }.get(
        (states["added"], states["removed"]),
        "changed_unresolved" if present in states.values() else "inconclusive",
    )
