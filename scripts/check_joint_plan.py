#!/usr/bin/env python3
"""Audit a pinned plan against a trusted, compiled Lean project and its API inventory."""

import argparse
import json
import re
import subprocess
import sys
from itertools import combinations
from pathlib import Path

from check_lean_axioms import lean_module_names
from check_theorem_locks import (
    definition_closures,
    extract_theorem_signatures,
    proof_dependencies,
)
from requirement_data import digest, encoded, exact, pinned_json, require, write_new

# Whole-file subset for simple, single-body adapters. Never skip an unsupported item.
IDENT = r"[A-Za-z_]\w*"
HEADERS = {
    ".go": rf"func\s+({IDENT})\s*\([^(){{}}]*\)\s*{IDENT}",
    ".rs": rf"(?:pub\s+)?fn\s+({IDENT})\s*\([^(){{}}]*\)\s*->\s*{IDENT}",
    ".cu": rf"__(?:device|global)__\s+{IDENT}\s+({IDENT})\s*\([^(){{}}]*\)",
}
TAGS = {"induction", "loop", "preservation", "progress", "boundary"}


def implementations(root):
    require(root.is_dir() and not root.is_symlink(), "missing implementation directory")
    found = set()
    for file in sorted(root.rglob("*")):
        require(not file.is_symlink(), "symlink in implementation")
        if file.is_dir():
            continue
        require(file.suffix in HEADERS, "unexpected implementation file")
        src = file.read_text().strip()
        forbidden = ("//", "/*", '"', "'", chr(96), "#", chr(92))
        require(not any(x in src for x in forbidden), "unsupported adapter syntax")
        if file.suffix == ".go":
            package = re.match(rf"package\s+{IDENT}\s+", src)
            require(package, "expected Go package")
            src = src[package.end() :]
        pattern = re.compile(HEADERS[file.suffix] + r"\s*\{[^{}]+\}\s*")
        require(src, "empty implementation")
        while src:
            match = pattern.match(src)
            require(match, "unsupported implementation declaration")
            key = file.relative_to(root).as_posix() + ":" + match[1]
            require(key not in found, "duplicate implementation")
            found.add(key)
            src = src[match.end() :]
    return found


def features(root):
    mods = list(lean_module_names(root, []).values())
    code = "".join(f"import {m}\n" for m in mods)
    code += Path(__file__).with_name("joint_inventory.lean").read_text()
    code += (
        "\n#eval JointInventory.inventory #["
        + ", ".join(chr(96) + m for m in mods)
        + "]\n"
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=root,
        input=code,
        check=False,
        capture_output=True,
        text=True,
        timeout=180,
    )
    rows = [x[6:] for x in proc.stdout.splitlines() if x.startswith("JOINT ")]
    require(proc.returncode == 0 and len(rows) == 1, "declaration audit failed")
    defs, proofs = set(), {}
    for name, info, direct in json.loads(rows[0]):
        require(name not in defs and name not in proofs, "duplicate declaration")
        if info is None:
            defs.add(name)
        else:
            for key in ("arguments", "guards"):
                info[key] = [digest(v.encode()) for v in info[key]]
            info["conclusion"] = sorted(info["conclusion"])
            info["proposition"] = digest(info["proposition"].encode())
            proofs[name] = dict(info, direct=sorted(direct))
    return defs, proofs


def similarity(a, b):
    x, y = set(a), set(b)
    return round(len(x & y) / len(x | y), 6) if x or y else 0


def index(root):
    found = extract_theorem_signatures(root)
    require(found, "no Lean theorems")
    # These existing helpers rebuild the modules and read kernel expressions.
    closures = definition_closures(root, found)
    graph = proof_dependencies(root, found)["theorems"]
    defs, proofs = features(root)
    require(
        set(proofs) == {v["declaration"] for v in graph.values()},
        "theorem inventory mismatch",
    )
    for key, row in graph.items():
        name = row["declaration"]
        proofs[name].update(
            file=found[key]["file"],
            label=key,
            statement_sha256=found[key]["sha256"],
            closure_sha256=closures[key],
            definitions=sorted(defs.intersection(row["spec_deps"])),
            used=sorted(set(row["proof_used_theorems"]) & proofs.keys()),
        )
    for name, target in proofs.items():
        candidates = []
        for other, lemma in proofs.items():
            if name == other or name in lemma["used"]:
                continue
            shared = sorted(set(target["definitions"]) & set(lemma["definitions"]))
            signature = (
                target["arguments"] == lemma["arguments"]
                and target["head"] == lemma["head"]
            )
            guards = similarity(target["guards"], lemma["guards"])
            if shared or signature or guards:
                definitions = similarity(target["definitions"], lemma["definitions"])
                candidates.append(
                    {
                        "theorem": other,
                        "shared": shared,
                        "signature": signature,
                        "guards": guards,
                        "score": 2 * definitions + signature + guards,
                    }
                )
        target["candidates"] = sorted(
            candidates, key=lambda x: (-x["score"], x["theorem"])
        )
    return {"definitions": sorted(defs), "theorems": proofs}


def names(xs, minimum=1):
    require(
        type(xs) is list
        and len(xs) >= minimum
        and all(isinstance(x, str) and x.strip() for x in xs)
        and len(set(xs)) == len(xs),
        "expected unique names",
    )
    return set(xs)


def audit(plan, inventory, functions):
    exact(plan, "schema units relations helpers baseline definitions closure_sha256")
    require(plan["schema"] == "joint_plan.v1", "invalid schema")
    proofs = inventory["theorems"]
    definitions = names(plan["definitions"])
    require(set(inventory["definitions"]) == definitions, "definition drift")
    baseline = names(plan["baseline"], 0)
    require(baseline <= proofs.keys(), "unknown baseline")
    assigned, units = set(), {}
    issues, overlaps = [], []
    for group, fields in [
        ("units", "target definition"),
        ("relations", "targets"),
        ("helpers", ""),
    ]:
        records = plan[group]
        require(
            type(records) is list and (group == "helpers" or records), "incomplete plan"
        )
        for row in records:
            exact(row, "theorem invariants premises " + fields)
            key = row["theorem"]
            require(key in proofs and key not in assigned, "unknown or reused theorem")
            assigned.add(key)
            require(names(row["invariants"]) <= TAGS, "unknown invariant")
            allowed = names(row["premises"], 0)
            require(allowed <= proofs.keys() - {key}, "unknown premise")
            proof = proofs[key]
            if set(proof["used"]) - allowed:
                issues.append(["undeclared premise", key])
            if proof["trivial"] and key not in baseline:
                issues.append(["trivial theorem", key])
            if group == "units":
                target, symbol = row["target"], row["definition"]
                require(
                    target not in units and symbol not in units.values(), "reused unit"
                )
                require(
                    symbol in definitions and symbol in proof["conclusion"],
                    "unbound unit",
                )
                units[target] = symbol
    require(units.keys() == functions and len(units) >= 2, "implementation drift")
    require(assigned == proofs.keys(), "undeclared proof")
    require(
        plan["closure_sha256"] == {k: v["closure_sha256"] for k, v in proofs.items()},
        "specification drift",
    )
    covered = set()
    for relation in plan["relations"]:
        targets = names(relation["targets"], 2)
        require(targets <= units.keys(), "unknown relation endpoint")
        actual = set(proofs[relation["theorem"]]["conclusion"]) & set(units.values())
        require(
            actual == {units[x] for x in targets},
            "relation does not connect declared APIs",
        )
        covered |= targets
    require(covered == functions, "missing cross-API coverage")
    for a, b in combinations(sorted(proofs), 2):
        if {a, b} <= baseline:
            continue
        left, right = proofs[a], proofs[b]
        score = similarity(left["direct"], right["direct"])
        same = all(left[k] == right[k] for k in ("arguments", "guards", "proposition"))
        if score >= 0.75 or same:
            overlaps.append({"pair": [a, b], "jaccard": score, "same_statement": same})
        if score == 1 or same:
            issues.append(["duplicate premises or statement", a, b])
    return {
        "schema": "factory.joint-audit.v1",
        "passed": not issues,
        "findings": issues,
        "overlaps": overlaps,
        "inventory": inventory,
        "checked": len(proofs),
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan", type=Path)
    mode.add_argument("--index", action="store_true")
    p.add_argument("--plan-sha256")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    try:
        require(bool(args.plan) == bool(args.plan_sha256), "incomplete plan pin")
        if args.index:
            report = {"schema": "factory.joint-index.v1", "inventory": index(args.root)}
        else:
            plan = pinned_json(args.plan, args.plan_sha256)
            functions = implementations(args.plan.parent / "impl")
            report = audit(plan, index(args.root), functions)
            report["plan_sha256"] = args.plan_sha256
        write_new(args.out, encoded(report))
        if report.get("findings"):
            print(report["findings"], file=sys.stderr)
            return 1
        print("Joint inventory:", len(report["inventory"]["theorems"]), "theorems")
        return 0
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        RecursionError,
        subprocess.TimeoutExpired,
    ) as exc:
        print("Joint plan rejected:", exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
