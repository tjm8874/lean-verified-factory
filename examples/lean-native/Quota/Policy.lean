namespace Quota

@[noinline] def fits (used request limit : Nat) : Bool :=
  decide (used + request ≤ limit)

theorem fits_iff (used request limit : Nat) :
    fits used request limit = true ↔ used + request ≤ limit := by
  simp only [fits, decide_eq_true_eq] <;> omega

theorem boundary (used request : Nat) :
    fits used request (used + request) = true :=
  (fits_iff ..).mpr (Nat.le_refl _)

end Quota
