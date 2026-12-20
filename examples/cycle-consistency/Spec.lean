namespace Window

def admits (n : Nat) : Bool :=
  decide (3 ≤ n) && decide (n < 9) && n != 6

def preview (n : Nat) : Option String :=
  if n = 14 ∨ n + 1 < 5 then some "open" else none

theorem upper (count : Nat) (h : 3 ≤ count ∧ count < 9) (ok : count ≠ 6) :
    count + 1 ≤ 9 ∧ ¬ (count = 6) := by
  exact ⟨h.2, ok⟩

end Window
