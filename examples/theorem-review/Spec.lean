namespace Ledger

structure Ticket where
  value : Nat

instance literal : OfNat Ticket 1 where
  ofNat := ⟨1⟩

def ceiling : Nat := (1 : Ticket).value
def quota : Nat := ceiling

theorem same : quota = ceiling := by rfl

theorem allowed (n : Nat) (h : n ≤ quota) : n ≤ quota := by
  exact h

theorem independent (n : Nat) : n = n := by rfl

end Ledger
