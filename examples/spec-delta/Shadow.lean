namespace Shadow

-- A proposed policy must imply the independent safety condition and
-- supply a witness contradicting the specified over-generalization.
def Aligned {α : Type} (candidate positive negative : α → Prop) : Prop :=
  (∀ x, candidate x → positive x) ∧ (∃ x, candidate x ∧ ¬ negative x)

def permitted (x : Nat) : Prop := x < 3
def safe (x : Nat) : Prop := x ≤ 2
def tooNarrow (x : Nat) : Prop := x < 2

theorem acceptance : Aligned permitted safe tooNarrow := by
  constructor
  · intro x h
    unfold permitted at h
    unfold safe
    omega
  · exact ⟨2, by unfold permitted; decide, by unfold tooNarrow; decide⟩

end Shadow
