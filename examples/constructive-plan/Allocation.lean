namespace Allocation

def grant (requested available : Nat) : Nat := min requested available

theorem withinBudget (requested available : Nat) :
    grant requested available ≤ available :=
  Nat.min_le_right _ _

theorem enough (requested available : Nat) (h : requested ≤ available) :
    grant requested available = requested :=
  Nat.min_eq_left h

theorem zeroFeasible (available : Nat) : ∃ n : Nat, n ≤ available :=
  ⟨0, Nat.zero_le _⟩

end Allocation
