#!/usr/bin/env python3
"""Audit pinned requirement slots against compiled declarations in a trusted Lake project."""

import argparse
import json
import operator
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from check_lean_axioms import audit_lean_dir, run_env_axiom_audit
from check_spec_clarification import inputs
from requirement_data import (
    digest,
    encoded,
    exact,
    pinned_json,
    read_json,
    require,
    write_new,
)

HELPER = Path(__file__).with_name("clause_inventory.lean")
EXAMPLE = HELPER.resolve().parents[1] / "examples/cycle-consistency"
FLIP = {"lt": "le", "le": "lt", "eq": "ne", "ne": "eq", "and": "or", "or": "and"}
OPS = {
    "lt": operator.lt,
    "le": operator.le,
    "eq": operator.eq,
    "ne": operator.ne,
    "add": operator.add,
    "and": operator.and_,
    "or": operator.or_,
    "not": operator.not_,
}


def lake(root, *args, code=None):
    proc = subprocess.run(
        ["lake", *args],
        cwd=root,
        input=code,
        text=True,
        check=False,
        capture_output=True,
        timeout=180,
    )
    require(proc.returncode == 0, (proc.stdout + proc.stderr)[-1200:] or "Lake failed")
    return proc.stdout


def inspect(root, targets):
    require(
        root.is_dir()
        and any((root / n).is_file() for n in ("lakefile.toml", "lakefile.lean")),
        "expected a trusted Lake project",
    )
    require(audit_lean_dir(root, set())["status"] == "PASS", "source audit failed")
    mods = sorted({t["module"] for t in targets})
    lake(root, "build", *mods)
    require(run_env_axiom_audit(root, mods)["status"] == "PASS", "axiom audit failed")
    imports = "".join(f"import {m}\n" for m in mods)
    code = imports + HELPER.read_text(encoding="utf-8")
    for t in targets:
        code += f"\n#eval ClauseAudit.extract `{t['module']} `{t['name']}\n"
    data = lake(root, "env", "lean", "-DwarningAsError=true", "--stdin", code=code)
    records = [json.loads(line) for line in data.splitlines()]
    require(
        [n for n, _ in records] == [t["name"] for t in targets], "incomplete inventory"
    )
    return imports, dict(records)


def boundaries(expr):
    if type(expr) is int:
        yield expr
    elif isinstance(expr, list) and expr[0] != "some":
        for child in expr[1:]:
            yield from boundaries(child)


def mutations(expr, path=()):
    if type(expr) is int:
        for value in (expr - 1, expr + 1):
            if value >= 0:
                yield path, value
    elif isinstance(expr, list) and expr[0] != "some":
        if expr[0] in FLIP:
            yield (*path, 0), FLIP[expr[0]]
        for i in range(1, len(expr)):
            yield from mutations(expr[i], (*path, i))


def replace(expr, path, value):
    if not path:
        return value
    i, *rest = path
    return [*expr[:i], replace(expr[i], rest, value), *expr[i + 1 :]]


def project(expr, n):
    """Interpret the independent requirement record on a concrete input."""
    if not isinstance(expr, list):
        return n if expr == "$0" else expr
    op, *args = expr
    if op == "some":
        return args[0]
    if op == "if":
        return project(args[1] if project(args[0], n) else args[2], n)
    return OPS[op](*(project(x, n) for x in args))


def render(expr):
    """Emit only closed grammar constructors, even for string data."""
    if expr == "$0":
        return "n"
    if expr is None:
        return "(none : Option String)"
    if type(expr) is bool:
        return str(expr).lower()
    if type(expr) is int:
        return f"({expr} : Nat)"
    op, *args = expr
    if op == "some":
        codes = ",".join(str(ord(c)) for c in args[0])
        return f"(some (String.ofList ([{codes}].map Char.ofNat)))"
    a = render(args[0])
    if op == "not":
        return f"(!{a})"
    b = render(args[1])
    if op == "if":
        return f"(if {a} then {b} else {render(args[2])})"
    symbol = {
        "lt": "<",
        "le": "≤",
        "eq": "==",
        "ne": "!=",
        "add": "+",
        "and": "&&",
        "or": "||",
    }[op]
    return (
        f"(decide ({a} {symbol} {b}))" if op in ("lt", "le") else f"({a} {symbol} {b})"
    )


def probe(root, imports, row, expected, cap):
    expr, name = row["result"], row["name"]
    changes = list(mutations(expr))
    require(1 <= len(changes) <= 64, "expected 1..64 mutations per definition")
    edges = sorted({v for v in boundaries(expr) if v <= cap})
    samples = inputs(
        {
            "schema": 1,
            "count": 64,
            "seed": 68,
            "topics": [
                {"id": "cycle", "question": name, "maximum": cap, "boundaries": edges}
            ],
        }
    )["cycle"]
    functions = [name] + [
        f"(fun (n : Nat) => {render(replace(expr, path, value))})"
        for path, value in changes
    ]
    code = imports + "import Lean.Data.Json\n"
    code += f"""
#eval show IO Unit from do
  for f in #[{", ".join(functions)}] do
    IO.println (Lean.toJson (#[{", ".join(map(str, samples))}].map f)).compress
"""
    output = lake(root, "env", "lean", "--stdin", code=code)
    streams = [json.loads(line) for line in output.splitlines()]
    require(len(streams) == len(functions), "missing Lean observations")
    original = streams[0]
    require(
        encoded(original) == encoded([project(expected, n) for n in samples]),
        f"{name}: original/projection mismatch",
    )
    row["mutants"] = []
    row["samples"] = len(samples)
    for (path, value), actual in zip(changes, streams[1:], strict=True):
        altered = replace(expected, path, value)
        projected = [project(altered, n) for n in samples]
        require(
            encoded(actual) == encoded(projected), f"{name}: mutant/projection mismatch"
        )
        witness = next(
            (
                {"input": n, "original": a, "mutant": b}
                for n, a, b in zip(samples, original, actual, strict=True)
                if a != b
            ),
            None,
        )
        row["mutants"].append({"path": path, "replacement": value, "witness": witness})
        if not witness:
            row["status"] = "NO_WITNESS"


def audit(root, spec, pin):
    exact(spec, "schema maximum targets")
    cap, targets = spec["maximum"], spec["targets"]
    require(
        spec["schema"] == "factory.cycle-requirements.v1"
        and type(cap) is int
        and 0 <= cap < 2**64,
        "invalid schema or maximum",
    )
    require(type(targets) is list and 1 <= len(targets) <= 32, "expected 1..32 targets")
    for t in targets:
        exact(t, "module name requirement kind guards result")
        for key in ("module", "name"):
            require(
                re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", t[key], re.ASCII),
                "invalid identifier",
            )
        require(
            isinstance(t["requirement"], str) and t["requirement"].strip(),
            "missing requirement",
        )
    require(len({t["name"] for t in targets}) == len(targets), "duplicate target")
    require(
        any(t["kind"] == "definition" for t in targets), "missing executable target"
    )
    imports, records = inspect(root, targets)
    rows = []
    for t in targets:
        name = t["name"]
        kind, guards, expr = records[name]
        file = Path(*t["module"].split(".")).with_suffix(".lean")
        row = {
            "name": name,
            "module": t["module"],
            "source_sha256": digest((root / file).read_bytes()),
            "kind": kind,
            "guards": guards,
            "result": expr,
            "status": "PASS",
        }
        if encoded(records[name]) != encoded([t["kind"], t["guards"], t["result"]]):
            row["status"] = "SLOT_MISMATCH"
        elif kind == "definition":
            probe(root, imports, row, t["result"], cap)
        rows.append(row)
    return {
        "schema": "factory.clause-inventory.v1",
        "requirements_sha256": pin,
        "passed": all(r["status"] == "PASS" for r in rows),
        "targets": rows,
    }


def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for file in ("lakefile.toml", "Spec.lean"):
            shutil.copyfile(EXAMPLE / file, root / file)
        shutil.copyfile(HELPER, root / "ClauseInventory.lean")
        with (root / "lakefile.toml").open("a") as f:
            f.write('\n[[lean_lib]]\nname = "ClauseInventory"\n')
        lake(root, "build", "ClauseInventory")
        require(
            run_env_axiom_audit(root, ["ClauseInventory"])["status"] == "PASS",
            "helper axiom audit failed",
        )
        with (root / "Spec.lean").open("a") as f:
            f.write("""
def flipped (n : Nat) : Bool := decide (n ≤ 9)
def shifted (n : Nat) : Bool := decide (n < 10)
def redundant (n : Nat) : Bool := decide (n < 9) && decide (n < 12)
""")
        spec = read_json(EXAMPLE / "requirements.json")
        for name in ("flipped", "shifted", "redundant"):
            expr = ["lt", "$0", 9]
            if name == "redundant":
                expr = ["and", expr, ["lt", "$0", 12]]
            spec["targets"].append(
                {
                    "module": "Spec",
                    "name": name,
                    "kind": "definition",
                    "requirement": "Below nine",
                    "result": expr,
                    "guards": [],
                }
            )
        result = audit(root, spec, digest(encoded(spec)))
        statuses = [r["status"] for r in result["targets"]]
        require(
            not result["passed"]
            and statuses
            == ["PASS"] * 3 + ["SLOT_MISMATCH", "SLOT_MISMATCH", "NO_WITNESS"],
            f"unexpected outcomes: {statuses}",
        )
        print("Cycle self-test PASS: KILL 3/3, false positives 0/3")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path, nargs="?")
    p.add_argument("--requirements", type=Path)
    p.add_argument("--requirements-sha256")
    p.add_argument("--out", type=Path)
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args()
    try:
        values = [args.root, args.requirements, args.requirements_sha256, args.out]
        if args.self_test:
            require(not any(values), "self-test takes no other arguments")
            self_test()
            return 0
        require(all(values), "missing project, requirements, pin or output")
        spec = pinned_json(args.requirements, args.requirements_sha256)
        result = audit(args.root, spec, args.requirements_sha256)
        write_new(args.out, encoded(result))
        for row in result["targets"]:
            print(row["name"], row["status"])
        return int(not result["passed"])
    except (
        ValueError,
        OSError,
        TypeError,
        RecursionError,
        subprocess.TimeoutExpired,
    ) as exc:
        print(f"cycle audit failed: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
