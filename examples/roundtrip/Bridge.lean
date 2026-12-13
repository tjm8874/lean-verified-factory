import Factory.Gen.Policy
import Rules

open Go2Lean Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace Factory

-- Equality in GoM requires a normal return for every input, including overflow.
theorem add_exact (x y : UInt32) :
    Policy.Add x y = pure (UInt32.ofNat (sumRule (· + ·) (Int.ofNat x.toNat)
      (Int.ofNat y.toNat)).toNat) := by
  rfl

theorem fits_exact (x y : UInt32) :
    Policy.Fits x y = pure (fitsRule (fun a b => decide (a ≤ b)) x y) := by
  rfl

theorem add_contract : Policy.Add.spec := by
  intro x y
  go_verify [Policy.Add]

theorem fits_contract : Policy.Fits.spec := by
  intro x y
  go_verify [Policy.Fits]

#print axioms add_exact
#print axioms fits_exact
#print axioms add_contract
#print axioms fits_contract

theorem remaining_exact (x y : UInt32) :
    Policy.Remaining x y = pure (remainingRule (fun a b => decide (a ≤ b)) (· - ·) cond 0 x y) := by
  unfold Policy.Remaining remainingRule fitsRule
  dsimp only
  split
  · rename_i h; rw [decide_eq_true h]; rfl
  · rename_i h; rw [decide_eq_false h]; rfl

#print axioms remaining_exact

end Factory
