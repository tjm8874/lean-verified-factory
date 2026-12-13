import Rules
import Live.Gen.Policy
import Generated.Gen.Policy
open Go2Lean

theorem budget_live (c u r : Int64) :
    Live.Policy.AllowProjectBudget c u r = pure (budget c u r) := by
  unfold Live.Policy.AllowProjectBudget budget budgetRule
  dsimp only
  split
  · rename_i h; rw [decide_eq_true h]; rfl
  · rename_i h; rw [decide_eq_false h]
    split
    · rename_i g; rw [decide_eq_true g]; rfl
    · rename_i g; rw [decide_eq_false g]; rfl

theorem budget_generated (c u r : Int64) :
    Generated.Policy.Budget c u r = pure (budget c u r) := budget_live c u r

theorem effect_live (t e p s n h r : Bool) :
    Live.Policy.AllowExternalEffect t e p s n h r = pure (effect t e p s n h r) := by
  cases t <;> cases e <;> rfl

theorem effect_generated (t e p s n h r : Bool) :
    Generated.Policy.Effect t e p s n h r = pure (effect t e p s n h r) :=
  effect_live t e p s n h r

-- A zero cap is an explicit branch before the used > cap test.
theorem budget_math (c u r : Int64) (hc : 0 ≤ c) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    budget c u r = true ↔
      (c = 0 ∧ r = 0) ∨ (0 < c ∧ u.toInt + r.toInt ≤ c.toInt) := by
  by_cases zero : c = 0
  · simp [budget, budgetRule, zero]
  have pos : 0 < c := by
    simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, ← Int64.toInt_inj] at hc zero ⊢
    omega
  have hr' : (0:Int) ≤ r.toInt := by simpa only [Int64.le_iff_toInt_le, Int64.toInt_zero] using hr
  by_cases over : u > c
  · simp [budget, budgetRule, zero, over, pos]
    have bad : c.toInt < u.toInt := Int64.lt_iff_toInt_lt.mp over
    omega
  have bound : u ≤ c := by simpa using over
  have sub := Int64.toInt_sub_of_le c u hu bound
  simp [budget, budgetRule, zero, over, pos]
  rw [Int64.le_iff_toInt_le, sub]
  omega

example : budget 0 1 0 = true := by decide
#print axioms budget_live
#print axioms budget_generated
#print axioms effect_live
#print axioms effect_generated
#print axioms budget_math
