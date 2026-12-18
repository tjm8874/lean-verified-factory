#!/usr/bin/env python3
"""Audit compiled Lean and Go on seeded boundary inputs, optionally mutating both sides."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from boundary_inputs import natural_samples
from check_lean_native import TOOLCHAIN, parse_manifest, require

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
QUOTA = EXAMPLES / "lean-native"
TRIP = EXAMPLES / "roundtrip"
DRIVER = EXAMPLES / "transfer"
MAX = 2**32 - 1

# Each probe changes one output column in exactly one process.
PROBES = {
    "quota": [("limit10", 0), ("strict", 0), ("swap", 0)],
    "words": [("subtract", 0), ("strict", 1), ("wrap", 2)],
}


def once(source, before, after):
    require(source.count(before) == 1, f"expected one mutation anchor {before!r}")
    return source.replace(before, after)


def oracle_source():
    dispatch = (QUOTA / "Main.lean").read_text()
    dispatch = once(dispatch, "import Quota.Policy", "")
    dispatch = once(dispatch, "def main ", "def quotaMain ")
    emit = once((TRIP / "Emit.lean").read_text(), "import Rules", "")
    emit = once(emit, "def main ", "def emitPolicy ")
    quota = (QUOTA / "Quota/Policy.lean").read_text()
    return "\n".join(
        [
            quota,
            dispatch,
            (TRIP / "Rules.lean").read_text(),
            emit,
            (DRIVER / "Oracle.lean.in").read_text(),
        ]
    )


def go_mutants(source):
    """Clone generated functions. Keep each baseline declaration intact."""
    edits = [
        ("Add", "return x + y", "return x - y"),
        ("Fits", "return x <= y", "return x < y"),
        ("Remaining", "if x <= y { return y - x }; return 0", "return y - x"),
    ]
    output = [source]
    for name, old, new in edits:
        declaration = "func " + name + "("
        lines = [line for line in source.splitlines() if line.startswith(declaration)]
        require(len(lines) == 1, f"missing unique generated function {name}")
        mutant = once(lines[0], declaration, "func Mutant" + name + "(")
        output.append(once(mutant, old, new))
    return "\n".join(output)


def build(work):
    # Both programs and all mutants are disposable. No in-place edits or old binaries.
    require(
        (QUOTA / "lean-toolchain").read_text().strip() == TOOLCHAIN, "unexpected Lean toolchain"
    )
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, CGO_ENABLED="0", GOWORK="off", GOFLAGS="")

    def run(*cmd):
        result = subprocess.run(
            cmd, cwd=work, env=env, check=False, capture_output=True, timeout=120
        )
        require(
            result.returncode == 0, (result.stdout + result.stderr).decode(errors="replace")[-2000:]
        )
        return result.stdout

    oracle, target = work / "oracle", work / "target"
    (work / "Transfer.lean").write_text(oracle_source())
    (work / "policy").mkdir()
    run("lean", "-c", "Transfer.c", "Transfer.lean")
    run("leanc", "-o", oracle, "Transfer.c")
    (work / "original.txt").write_bytes(run(oracle, "emit"))
    source = work / "policy/policy_gen.go"
    source.write_text(go_mutants(source.read_text()))
    (work / "main.go").write_bytes((DRIVER / "main.go.in").read_bytes())
    (work / "go.mod").write_text("module example.org/roundtrip\n\ngo 1.23\n")
    run("go", "build", "-trimpath", "-o", target, ".")
    return oracle, target


def vectors(seed, count, manifest, emitted):
    # Use the pinned fixture's sample domain and the actual manifest arguments.
    pairs = [tuple(map(int, row.split()[:2])) for row in emitted.splitlines()]
    require(
        len(pairs) == len(set(pairs)) == 81 and (MAX, MAX) in pairs and (0, 0) in pairs,
        "unexpected roundtrip fixture",
    )
    probes = [tuple(map(int, item["args"])) for item in manifest["probes"] if not item["exit"]]
    require(probes and all(len(row) == 3 for row in probes), "expected Nat quota triples")
    random = list(
        zip(natural_samples(seed, count, MAX)[4:], natural_samples(seed + 1, count, MAX)[4:])
    )
    words = list(dict.fromkeys(pairs + random + [(a, a) for a, _ in random]))
    # Nat includes values beyond machine width. Include the hard-coded-10 witnesses.
    amounts = pairs + [(a, b) for a, b, _ in probes] + [(2**64, 1), (2**128, 0)] + random
    quota = [(x, y, z) for x, y in amounts for z in (max(0, x + y - 1), x + y, x + y + 1)]
    return {"quota": list(dict.fromkeys(quota)), "words": words}, len(random)


def execute(binary, domain, mode, cases):
    data = "".join(" ".join(map(str, row)) + "\n" for row in cases).encode()
    proc = subprocess.run(
        [binary, domain, mode], input=data, check=False, capture_output=True, timeout=20
    )
    return proc.returncode, proc.stdout, proc.stderr


def rows(binary, domain, mode, cases):
    code, out, err = execute(binary, domain, mode, cases)
    require(code == 0 and not err, f"{domain}/{mode} exit={code} stderr={err[:200]!r}")
    pattern = rb"(allow|deny)\n" if domain == "quota" else rb"([0-9]+) (true|false) ([0-9]+)\n"
    lines = out.splitlines(keepends=True)
    require(len(lines) == len(cases) > 0, f"{domain}/{mode}: missing or extra output")
    parsed = []
    for line in lines:
        match = re.fullmatch(pattern, line)
        require(match, f"{domain}/{mode}: malformed output {line[:100]!r}")
        if domain == "words":
            for word in match[1], match[3]:
                require(
                    len(word) <= 10 and int(word) <= MAX and str(int(word)).encode() == word,
                    f"noncanonical UInt32 output {word[:20]!r}",
                )
        parsed.append([value.decode() for value in match.groups()])
    return parsed


def compare(cases, lean, go, column):
    require(len(cases) == len(lean) == len(go) > 0, "incomplete comparison")
    for args, a, b in zip(cases, lean, go):
        if a[column] != b[column]:
            return {"input": list(args), "lean": a[column], "go": b[column]}
    return None


def controls(oracle, target, manifest):
    original = [
        ("quota", item["args"], (item["exit"], item["stdout"].encode(), item["stderr"].encode()))
        for item in manifest["probes"]
    ]
    errors = {"quota": "usage: quota USED REQUEST LIMIT\n", "words": "expected two UInt32 values\n"}
    invalid = {
        "quota": [("?", 1, 2), (0, 0), (0, 0, -1)],
        "words": [(-1, 0), (0, MAX + 1), ("?", 0), (0,)],
    }
    for domain, cases in invalid.items():
        original.extend((domain, args, (2, b"", errors[domain].encode())) for args in cases)
    for domain, args, expected in original:
        for binary in (oracle, target):
            actual = execute(binary, domain, "base", [args])
            require(
                actual == expected, f"{binary.name} {domain} {args}: {actual!r} != {expected!r}"
            )
    return len(original)


def binary_hash(path):
    with path.open("rb") as binary:
        return hashlib.file_digest(binary, "sha256").hexdigest()


def audit(oracle, target, seed, count, mutate):
    require(not oracle.samefile(target), "oracle and implementation must be separate")
    manifest = parse_manifest((QUOTA / "lean-native.json").read_bytes())
    require([m["rule"] for m in manifest["rules"]] == ["Quota.fits"], "unexpected quota rules")
    rules = {
        "quota": [("Quota.fits", manifest["rules"][0]["theorems"])],
        "words": [(n, ["Factory." + n.lower() + "_exact"]) for n in ("Add", "Fits", "Remaining")],
    }
    bridge = (TRIP / "Bridge.lean").read_text()
    for _, (link,) in rules["words"]:
        name = link.split(".")[-1]
        require(
            re.search(rf"^theorem {name}\b", bridge, re.MULTILINE),
            f"missing bridge declaration {link}",
        )
    emitted = oracle.with_name("original.txt").read_text()
    data, draws = vectors(seed, count, manifest, emitted)
    fixed, _ = vectors(seed, 0, manifest, emitted)
    report = {
        "schema": 1,
        "seed": seed,
        "requested_pairs": count,
        "lean_toolchain": TOOLCHAIN,
        "binaries_sha256": {x.name: binary_hash(x) for x in [oracle, target]},
        "random_pairs": draws,
        "harness_mutation": mutate,
        "controls": controls(oracle, target, manifest),
        "rules": [],
        "passed": True,
    }
    require(len(set(report["binaries_sha256"].values())) == 2, "identical binary contents")
    for domain, cases in data.items():
        boundary_cases = len(fixed[domain])
        lean = rows(oracle, domain, "base", cases)
        go = rows(target, domain, "base", cases)
        for column, (rule, theorems) in enumerate(rules[domain]):
            example = compare(cases, lean, go, column)
            result = {
                "rule": rule,
                "theorems": theorems,
                "domain": domain,
                "cases": len(cases),
                "boundary_cases": boundary_cases,
                "seeded_cases": len(cases) - boundary_cases,
                "counterexample": example,
                "mutations": [],
            }
            report["rules"].append(result)
            if example:
                report["passed"] = False
                continue
            if not mutate:
                continue
            for mode, index in PROBES[domain]:
                if column != index:
                    continue
                for side, binary in [("lean", oracle), ("go", target)]:
                    changed = rows(binary, domain, mode, cases)
                    witness = (
                        compare(cases, changed, go, column)
                        if side == "lean"
                        else compare(cases, lean, changed, column)
                    )
                    result["mutations"].append({"side": side, "mode": mode, "witness": witness})
                    if not witness:
                        report["passed"] = False
            tests = result["mutations"]
            require(tests, f"no mutation probes for {rule}")
            result["kill_rate"] = sum(bool(m["witness"]) for m in tests) / len(tests)
    if mutate:
        by_side = {}
        for side in ("lean", "go"):
            probes = [m for rule in report["rules"] for m in rule["mutations"] if m["side"] == side]
            killed = sum(bool(m["witness"]) for m in probes)
            expected = sum(map(len, PROBES.values()))
            by_side[side] = {
                "expected": expected,
                "executed": len(probes),
                "killed": killed,
                "kill_rate": killed / expected,
            }
            if killed != expected:
                report["passed"] = False
        report["mutation_summary"] = by_side
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=59)
    parser.add_argument(
        "--count", type=int, default=64, help="random pairs in addition to boundaries"
    )
    parser.add_argument("--harness-mutation", action="store_true")
    parser.add_argument("--out", type=Path, help="also save the JSON receipt here")
    args = parser.parse_args(argv)
    if not 1 <= args.count <= 10000:
        parser.error("--count must be in 1..10000")
    try:
        with tempfile.TemporaryDirectory() as tmp:
            binaries = build(Path(tmp))
            report = audit(*binaries, args.seed, args.count, args.harness_mutation)
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        report = {"passed": False, "error": str(exc)}
    payload = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(payload)
    print(payload, end="")
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
