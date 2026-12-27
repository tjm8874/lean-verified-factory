"""Exact finite probes and kernel-checked counterexamples for polynomial bounds.

Inputs are data only. Coefficients are in ascending order, with one strictly
positive denominator per polynomial. Lean uses cross products over Int.
"""
import argparse
from fractions import Fraction
from itertools import zip_longest
from math import comb
import json
import operator
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_axioms import STANDARD_AXIOMS
from layer_certificate import PROJECT
from proof_routing import recommendation
from requirement_data import digest, encoded, exact, pinned_json, read_json, require, write_new

OPS = {"<": operator.lt, "≤": operator.le, "=": operator.eq}


def integer(n):
    require(type(n) is int and abs(n) < 2**63, "expected signed integer")
    return n


def polynomial(values):
    require(type(values) is list and 1 <= len(values) <= 9, "invalid coefficient vector")
    return [integer(n) for n in values]


def ratio(data):
    exact(data, "coefficients denominator")
    denominator = integer(data["denominator"])
    require(denominator > 0, "denominator must be positive")
    return polynomial(data["coefficients"]), denominator


def value(poly, x):
    coeffs, denominator = poly
    return Fraction(sum(a * x**i for i, a in enumerate(coeffs)), denominator)


def expr(coeffs):
    result = f"({coeffs[-1]})"
    for a in reversed(coeffs[:-1]):
        result = f"(({a}) + x * {result})"
    return result


def check_kernel(source, names):
    """Compile only templates with validated integer literals and fixed operators."""
    source += "".join(f"#print axioms {name}\n" for name in names)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "lean-toolchain").write_bytes((PROJECT / "lean-toolchain").read_bytes())
        (root / "Claims.lean").write_text(source)
        for cmd in (["lean", "-DmaxHeartbeats=300000", "-o", "Claims.olean", "Claims.lean"],
                    ["leanchecker", "Claims"]):
            p = subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_PATH=tmp),
                               text=True, capture_output=True, timeout=60)
            require(p.returncode == 0, "kernel replay failed: " + (p.stdout + p.stderr)[-600:])
            if cmd[0] == "lean":
                for name in names:
                    marker = re.findall(rf"^'{name}' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])$",
                                        p.stdout, re.M)
                    require(len(marker) == 1 and set(filter(None, marker[0].split(", "))) <= STANDARD_AXIOMS,
                            "missing or unsupported proof axioms")
    return source


def parse_goal(goal):
    exact(goal, "lo hi lhs op rhs")
    lo, hi = integer(goal["lo"]), integer(goal["hi"])
    op = goal["op"]
    require(lo <= hi and type(op) is str and op in OPS, "empty domain or invalid relation")
    return lo, hi, op, ratio(goal["lhs"]), ratio(goal["rhs"])


def strength(goal):
    """Compare the reference output and four deliberately altered implementations."""
    lo, hi, op, left, right = parse_goal(goal)
    require(hi - lo < 64, "strength checks require at most 64 inputs")
    samples = [(x, value(left, x), value(right, x)) for x in range(lo, hi + 1)]
    check = OPS[op]
    result = dict(goal_sha256=digest(encoded(goal)), inputs=len(samples))
    for x, expected, bound in samples:
        if not check(expected, bound):
            return dict(result, status="REFERENCE_MISMATCH", witness=x)
    cases = {}
    for name, change in (("zero", lambda y: 0), ("negate", operator.neg),
                         ("increment", lambda y: y + 1), ("decrement", lambda y: y - 1)):
        different = [(x, change(y), limit) for x, y, limit in samples if change(y) != y]
        rejected = next((x for x, candidate, limit in different if not check(candidate, limit)), None)
        if not different:
            cases[name] = dict(status="equivalent")
        elif rejected is None:
            cases[name] = dict(status="survived", witness=different[0][0])
        else:
            cases[name] = dict(status="killed", witness=rejected)
    weak = any(row["status"] == "survived" for row in cases.values())
    return dict(result, status="UNDERCONSTRAINED" if weak else "NO_SURVIVORS", mutants=cases)


def turning_points(coefficients, lo, hi):
    """Partition an integer interval into monotone pieces of a polynomial."""
    points = {lo, hi}
    if hi - lo < 2 or len(coefficients) <= 2:
        return points
    # Delta(x) = P(x+1) - P(x) has one less degree. Where Delta is
    # monotone, a binary search locates the switch in the direction of P.
    delta = [sum(comb(i, j) * coefficients[i] for i in range(j + 1, len(coefficients)))
             for j in range(len(coefficients) - 1)]
    if not any(delta):
        return points

    def slope(x):
        return sum(c * x**i for i, c in enumerate(delta))

    cuts = sorted(turning_points(delta, lo, hi - 1))
    for a, b in zip(cuts, cuts[1:]):
        first, last = slope(a), slope(b)
        if first == 0:
            points.add(a)
        if last == 0:
            points.add(b)
        if first * last < 0:
            while b - a > 1:
                mid = (a + b) // 2
                if first * slope(mid) > 0:
                    a = mid
                else:
                    b = mid
            points.add(b)
    return points


def probes(goal, witness=None):
    lo, hi, op, left, right = parse_goal(goal)
    check = lambda n: OPS[op](value(left, n), value(right, n))
    # Search the difference: extrema of either operand alone can miss a violation.
    gap = [a * right[1] - b * left[1]
           for a, b in zip_longest(left[0], right[0], fillvalue=0)]
    points = sorted(turning_points(gap, lo, hi) |
                    {n for n in (lo + 1, -1, 0, 1, hi - 1) if lo <= n <= hi})
    if witness is not None:
        integer(witness)
    else:
        witness = next((n for n in points if not check(n)), None)
    source = ("import Std\n"
              f"def lhs (x : Int) : Int := {expr(left[0])} * {right[1]}\n"
              f"def rhs (x : Int) : Int := {expr(right[0])} * {left[1]}\n")
    names = []
    for i, n in enumerate(points):
        name = f"sample{i}"
        names.append(name)
        test = f"lhs ({n}) {op} rhs ({n})"
        prop = test if check(n) else f"¬ ({test})"
        source += f"theorem {name} : {prop} := by decide\n"
    if witness is not None:
        names.append("refutation")
        source += (f"theorem refutation : ¬ (∀ x : Int, ({lo}) ≤ x ∧ x ≤ ({hi}) → lhs x {op} rhs x) := by\n"
                   "  intro h\n"
                   f"  exact (by decide : ¬ (lhs ({witness}) {op} rhs ({witness}))) (h ({witness}) (by decide))\n")
    result = dict(goal_sha256=digest(encoded(goal)), samples=points, witness=witness)
    try:
        proof = check_kernel(source, names)
    except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
        if witness is None:
            raise
        return dict(result, status="WITNESS-UNCERTIFIED", error=str(exc),
                    routing=dict(response="human_review", retry_limit=0)), None
    if witness is None:
        return dict(result, status="INCONCLUSIVE", samples_sha256=digest(proof.encode())), proof
    pin = digest(proof.encode())
    route = recommendation(dict(kind="NUMERIC", witness={"x": witness}, proof_sha256=pin))
    return dict(result, status="REFUTED", proof_sha256=pin, routing=route), proof


def identity(problem, cofactors):
    """Check P = sum(C_i * G_i) for every integer x, with fixed P and G."""
    exact(problem, "target generators")
    generators = problem["generators"]
    require(type(generators) is list and type(cofactors) is list and
            0 < len(generators) == len(cofactors) <= 8, "cofactor count")
    terms = [f"({expr(polynomial(g))}) * ({expr(polynomial(c))})"
             for g, c in zip(generators, cofactors)]
    goal = expr(polynomial(problem["target"])) + " = " + " + ".join(terms)
    proof = check_kernel(f"import Std\ntheorem identity (x : Int) : {goal} := by grind\n", ["identity"])
    return dict(status="VERIFIED", proof_sha256=digest(proof.encode())), proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("--sha256", required=True)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--strength", action="store_true",
                       help="test whether the postcondition excludes changed outputs on the full finite domain")
    group.add_argument("--witness", type=int)
    group.add_argument("--cofactors", type=Path)
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    problem = pinned_json(args.problem, args.sha256)
    if args.strength:
        if args.proof:
            parser.error("--strength is a diagnostic and emits no Lean proof")
        report, proof = strength(problem), None
    elif args.cofactors:
        report, proof = identity(problem, read_json(args.cofactors))
    else:
        report, proof = probes(problem, args.witness)
    if args.proof and proof:
        write_new(args.proof, proof.encode())
    print(json.dumps(report, sort_keys=True))
    return int(report["status"] in ("REFUTED", "WITNESS-UNCERTIFIED", "UNDERCONSTRAINED", "REFERENCE_MISMATCH"))


if __name__ == "__main__":
    raise SystemExit(main())
