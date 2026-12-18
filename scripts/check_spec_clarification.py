#!/usr/bin/env python3
"""Find distinguishing inputs for pairs of reviewed Lean definitions before Gate 1."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from boundary_inputs import natural_samples
from check_lean_axioms import ENV_AUDIT_LEAN_TEMPLATE, audit_lean_dir

TOOLCHAIN = "leanprover/lean4:v4.36.0"
RUNNER = """import Lean.Data.Json
import Candidates

def main : IO Unit := do
  let stdin ← IO.getStdin
  let pairs : Array ((Nat → Option String) × (Nat → Option String)) :=
    #[PAIRS]
  for (a, b) in pairs do
    let input ← stdin.getLine
    for x in input.trimAscii.toString.splitOn " " do
      let some n := x.toNat? | throw (IO.userError "invalid input")
      IO.println (Lean.toJson (n, a n, b n)).compress
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(items):
    result = {}
    for key, value in items:
        require(key not in result, f"duplicate key: {key}")
        result[key] = value
    return result


def encoded(data):
    return (
        json.dumps(data, sort_keys=True, ensure_ascii=False, indent=2) + "\n"
    ).encode()


def inputs(manifest):
    require(
        isinstance(manifest, dict)
        and set(manifest) == {"schema", "seed", "count", "topics"},
        "invalid topics manifest",
    )
    seed, count, topics = (manifest[k] for k in ("seed", "count", "topics"))
    require(
        type(manifest["schema"]) is int and manifest["schema"] == 1, "invalid schema"
    )
    require(
        type(seed) is int and type(count) is int and 1 <= count <= 4096,
        "invalid seed/count",
    )
    require(
        isinstance(topics, list) and 1 <= len(topics) <= 32, "expected 1..32 topics"
    )
    vectors = {}
    for item in topics:
        require(
            isinstance(item, dict)
            and set(item) == {"id", "question", "maximum", "boundaries"},
            "invalid topic",
        )
        name, cap, edges = item["id"], item["maximum"], item["boundaries"]
        require(
            isinstance(name, str)
            and re.fullmatch("[a-z][a-zA-Z0-9_]*", name)
            and name not in vectors,
            f"invalid or duplicate id: {name}",
        )
        require(
            isinstance(item["question"], str) and item["question"].strip(),
            "missing question",
        )
        require(type(cap) is int and 0 <= cap < 2**64, "invalid maximum")
        require(
            isinstance(edges, list)
            and len(edges) <= 128
            and all(type(x) is int and 0 <= x <= cap for x in edges),
            "invalid boundaries",
        )
        points = set(natural_samples(seed, count, cap))
        for x in edges:
            points.update(n for n in (x - 1, x, x + 1) if 0 <= n <= cap)
        # Also search the low prefix exhaustively, independently of the seed.
        points.update(range(min(cap + 1, 256)))
        vectors[name] = sorted(points)
    return vectors


def lean(work, *args, stdin=""):
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", *args],
        cwd=work,
        check=False,
        input=stdin,
        encoding="utf-8",
        capture_output=True,
        timeout=45,
        env={**os.environ, "ELAN_TOOLCHAIN": TOOLCHAIN, "LEAN_PATH": str(work)},
    )
    require(proc.returncode == 0, (proc.stderr + proc.stdout).strip() or "Lean failed")
    return proc.stdout


def compare(work, vectors):
    pairs = ", ".join(f"(Candidates.{k}A, Candidates.{k}B)" for k in vectors)
    (work / "Probe.lean").write_text(RUNNER.replace("PAIRS", pairs), encoding="utf-8")
    lean(work, "-o", "Candidates.olean", "Candidates.lean")
    batch = "".join(" ".join(map(str, points)) + "\n" for points in vectors.values())
    stream = iter(
        lean(work, "--run", "Probe.lean", stdin=batch).removesuffix("\n").split("\n")
    )
    found = {}
    for name, points in vectors.items():
        for value in points:
            n, pair = json.loads(next(stream, "[]"))
            require(
                type(n) is int
                and n == value
                and isinstance(pair, list)
                and len(pair) == 2
                and all(x is None or isinstance(x, str) for x in pair),
                "invalid Lean response",
            )
            if pair[0] != pair[1] and name not in found:
                found[name] = {"input": n, "A": pair[0], "B": pair[1]}
    require(next(stream, None) is None, "unexpected extra Lean output")
    return found


# Names are validated identifiers. Only the generated theorem is accepted as
# evidence. Recompile from the sampled bytes and audit both imported modules.
PROOF = """import Lean
import Candidates
theorem boundedAgreement : ∀ n : Nat, n ≤ CAP →
    Candidates.TOPICA n = Candidates.TOPICB n := by
  intro n h
  unfold Candidates.TOPICA Candidates.TOPICB
  repeat' first | rfl | split | omega
"""
AUDIT = ENV_AUDIT_LEAN_TEMPLATE.format(
    imports="import Agreement", module_names="`Candidates, `Agreement"
)


def prove_agreement(work, key, cap):
    script = PROOF.replace("CAP", str(cap)).replace("TOPIC", key)
    (work / "Agreement.lean").write_text(script, encoding="utf-8")
    if audit_lean_dir(work, set())["status"] != "PASS":
        return None
    try:
        lean(work, "-o", "Agreement.olean", "Agreement.lean")
        result = lean(work, "--stdin", stdin=AUDIT)
    except (ValueError, subprocess.TimeoutExpired):
        return None
    if not re.fullmatch(r"ENV_AXIOM_AUDIT_PASS:[1-9][0-9]*", result.strip()):
        return None
    return hashlib.sha256(encoded([TOOLCHAIN, script, AUDIT]) +
                          (work / "Candidates.lean").read_bytes()).hexdigest()


def write(path, data):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        tmp.write(data)
    os.replace(tmp.name, path)


def check(root: Path, record=(), emit=False, prove=False):
    paths = [
        root / f
        for f in ("topics.json", "Candidates.lean", "answers.json", "Resolved.lean")
    ]
    require(all(not p.is_symlink() for p in paths), "symlinks are not supported")
    plan, source, ledger, target = paths
    manifest = json.loads(plan.read_bytes(), object_pairs_hook=unique)
    vectors = inputs(manifest)
    code = source.read_bytes()
    answers = (
        json.loads(ledger.read_bytes(), object_pairs_hook=unique)
        if ledger.exists()
        else {}
    )
    require(
        isinstance(answers, dict) and answers.keys() <= vectors.keys(),
        "unexpected ledger entry",
    )
    picks = unique(arg.split("=", 1) for arg in record)
    require(
        picks.keys() <= vectors.keys() and all(v in ("A", "B") for v in picks.values()),
        "expected a known topic and A or B",
    )
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Candidates.lean").write_bytes(code)
        witnesses = compare(work, vectors)
        require(
            picks.keys() <= witnesses.keys(),
            "cannot answer without a distinguishing input",
        )
        # Bind decisions to the exact code and probes, including their order.
        basis = hashlib.sha256(
            encoded([TOOLCHAIN, manifest, vectors]) + code
        ).hexdigest()
        rows, bindings = [], []
        for topic in manifest["topics"]:
            key, cap = topic["id"], topic["maximum"]
            total = len(vectors[key])
            row = {
                "id": key,
                "question": topic["question"],
                "tested": total,
                "exhaustive": total == cap + 1,
            }
            choice = None
            if key in witnesses:
                evidence = {
                    "basis_sha256": basis,
                    "question": topic["question"],
                    **witnesses[key],
                }
                row.update(witnesses[key])
                if key in picks:
                    answers[key] = {**evidence, "choice": picks[key]}
                if key not in answers:
                    row["status"] = "pending"
                elif any(
                    encoded(answers[key]) == encoded({**evidence, "choice": pick})
                    for pick in ("A", "B")
                ):
                    choice = answers[key]["choice"]
                    row["status"] = "answered"
                else:
                    row["status"] = "stale"
            elif key in answers:
                row["status"] = "stale"
            elif row["exhaustive"]:
                row["status"], choice = "equal_on_domain", "A"
            else:
                row["status"] = "inconclusive"
                if prove:
                    digest = prove_agreement(work, key, cap)
                    if digest:
                        row.update(status="proved_equal", proof_sha256=digest)
                        choice = "A"
            if choice:
                row["choice"] = choice
                bindings.append(
                    f"def {key} (n : Nat) : Option String :=\n"
                    f"  if n ≤ {cap} then Candidates.{key}{choice} n else none"
                )
            rows.append(row)
        ready = len(bindings) == len(rows)
        status = "blocked"
        if ready:
            proofs = [r["proof_sha256"] for r in rows if "proof_sha256" in r]
            header = "".join(f"-- Bounded agreement SHA-256 {p}\n" for p in proofs)
            spec = (
                f"{header}-- Clarification basis SHA-256 {basis}\n"
                "import Candidates\n\nnamespace Resolved\n\n"
                + "\n\n".join(bindings)
                + "\n\nend Resolved\n"
            ).encode()
            (work / target.name).write_bytes(spec)
            lean(work, target.name)
            status = (
                "final"
                if emit or (target.exists() and target.read_bytes() == spec)
                else "drift"
            )
        if picks:
            write(ledger, encoded(answers))
        if ready and emit:
            write(target, spec)
        return {"status": status, "basis_sha256": basis, "topics": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--record", action="append", default=[], metavar="TOPIC=A")
    parser.add_argument(
        "--emit", action="store_true", help="write Resolved.lean only when settled"
    )
    parser.add_argument("--prove", action="store_true",
                        help="try a kernel proof only for inconclusive sampled pairs")
    args = parser.parse_args()
    try:
        report = check(args.directory, args.record, args.emit, args.prove)
    except (OSError, ValueError, TypeError, subprocess.TimeoutExpired) as exc:
        print(f"clarification failed: {exc}", file=sys.stderr)
        return 2
    sys.stdout.buffer.write(encoded(report))
    return 0 if report["status"] == "final" else 1


if __name__ == "__main__":
    sys.exit(main())
