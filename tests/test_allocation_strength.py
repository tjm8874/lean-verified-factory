import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from allocation_strength import evaluate
from check_numeric_claim import check_kernel
from proof_routing import classify


class Strength(unittest.TestCase):
    def test_two_policies(self):
        weak, strong = evaluate(False), evaluate(True)
        self.assertEqual(weak["survivors"], ["zero_when_short"])
        alt = weak["mutants"]["zero_when_short"]
        self.assertEqual((alt["differences"], alt["witness"]), (2016, [2, 1, 1, 0]))
        self.assertEqual(strong["survivors"], [])
        self.assertEqual(strong, evaluate(True))
        check_kernel("""import Std
def alt (r a : Nat) := if r ≤ a then r else 0
theorem valid (r a : Nat) : alt r a ≤ a ∧ (r ≤ a → alt r a = r) := by
  unfold alt
  split <;> omega
theorem separates (r a : Nat) : alt r a ≠ min r a ↔ 0 < a ∧ a < r := by
  unfold alt
  split <;> omega
theorem exactRule (r a y : Nat) (cap : y ≤ a) (ok : r ≤ a → y = r) :
    (a ≤ r → a ≤ y) ↔ y = min r a := by omega
""", ["valid", "separates", "exactRule"])

    def test_ambiguous_numerals(self):
        claims = ["import Std"]
        names = []
        for bits in (8, 16, 32):
            for k in range(4):
                for op in ("=", "≤", "<"):
                    lhs, rhs = 2**bits+k, k+int(op == "<")
                    goal = f"{lhs} {op} {rhs}"
                    self.assertEqual(classify(dict(goal=goal, evidence="unsolved goals\n⊢ " + goal)),
                                     "unverified_numeric")
                    for typ in ["Nat", f"UInt{bits}", f"BitVec {bits}", f"Fin (2^{bits})"]:
                        name = f"typed{len(names)}"
                        names.append(name)
                        neg = "¬" if typ == "Nat" else ""
                        claims.append(f"theorem {name} : {neg} (({lhs} : {typ}) {op} {rhs}) := by decide")
        self.assertEqual(len(names), 144)
        check_kernel("\n".join(claims) + "\n", names)
