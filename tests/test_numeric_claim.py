import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_numeric_claim import probes, identity, strength, turning_points


def fraction(*coefficients):
    return {"coefficients": list(coefficients), "denominator": 3}


class Numeric(unittest.TestCase):
    def test_boundary_and_untrusted_witness(self):
        goal = dict(lo=-2, hi=8, lhs=fraction(0, 1), op="≤", rhs=fraction(8))
        self.assertEqual(probes(goal)[0]["status"], "INCONCLUSIVE")
        for wrong in (dict(goal, op="<"), dict(goal, rhs=fraction(7)),
                      dict(goal, lhs=fraction(0, -1), rhs=fraction(1))):
            report, proof = probes(wrong)
            self.assertEqual(report["status"], "REFUTED", report)
            self.assertIn("theorem refutation", proof)
            self.assertEqual(report["routing"]["cause"], "counterexample")
            self.assertEqual(report["routing"]["retry_limit"], 0)
        for witness in (0, 9):
            report, proof = probes(goal, witness)
            self.assertEqual(report["status"], "WITNESS-UNCERTIFIED")
            self.assertIsNone(proof)
            self.assertNotIn("proof_sha256", report)
        for invalid in (dict(goal, lo=9), dict(goal, op="unknown"), dict(goal, hi=True)):
            with self.assertRaises(ValueError):
                probes(invalid)

    def test_interior_refutation(self):
        # (x - 13)^2 is positive at all of the old boundary samples.
        goal = dict(lo=0, hi=1000, lhs=fraction(0), op="<", rhs=fraction(169, -26, 1))
        report, proof = probes(goal)
        self.assertEqual((report["status"], report["witness"]), ("REFUTED", 13))
        self.assertIn("theorem refutation", proof)
        # Both sides are increasing. Their difference turns at 13.
        goal.update(lhs=fraction(0, 90), rhs={"coefficients": [169, 34, 1], "denominator": 2})
        report, _ = probes(goal)
        self.assertEqual((report["status"], report["witness"]), ("REFUTED", 13))
        self.assertEqual(probes(goal, 1)[0]["status"], "WITNESS-UNCERTIFIED")

    def test_integer_turning_points(self):
        rng = random.Random(81)
        for degree in range(9):
            for _ in range(100):
                poly = [rng.randrange(-10, 11) for _ in range(degree + 1)]
                lo = rng.randrange(-20, 1)
                hi = rng.randrange(lo, 21)
                cuts = sorted(turning_points(poly, lo, hi))
                self.assertEqual((cuts[0], cuts[-1]), (lo, hi))
                for a, b in zip(cuts, cuts[1:]):
                    values = [sum(c*x**i for i, c in enumerate(poly)) for x in range(a, b+1)]
                    self.assertTrue(values == sorted(values) or values == sorted(values, reverse=True),
                                    (poly, a, b, values))
        n = 10**9
        self.assertIn(n, turning_points([n*n, -2*n, 1], -2**62, 2**62))

    def test_strength(self):
        goal = dict(lo=0, hi=5, lhs=fraction(0, 1), op="≤", rhs=fraction(0, 1))
        weak = strength(goal)
        self.assertEqual(weak["status"], "UNDERCONSTRAINED")
        self.assertEqual(weak["mutants"]["zero"], dict(status="survived", witness=1))
        self.assertEqual(weak["mutants"]["increment"], dict(status="killed", witness=0))
        self.assertEqual(strength(dict(goal, op="="))["status"], "NO_SURVIVORS")
        fixed = strength(dict(goal, op="=", hi=0))
        self.assertEqual(fixed["mutants"]["zero"]["status"], "equivalent")
        self.assertEqual(strength(dict(goal, op="<"))["status"], "REFERENCE_MISMATCH")
        with self.assertRaises(ValueError):
            strength(dict(goal, hi=64))

    def test_cofactor(self):
        problem = dict(target=[-1, 0, 1], generators=[[-1, 1]])
        self.assertEqual(identity(problem, [[1, 1]])[0]["status"], "VERIFIED")
        with self.assertRaisesRegex(ValueError, "kernel replay failed"):
            identity(problem, [[2, 1]])
        for c in ([], [[True]], [["1"]]):
            with self.assertRaises(ValueError):
                identity(problem, c)
