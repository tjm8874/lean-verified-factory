import Factory.Gen.Policy
import Model

open Factory Go2Lean

theorem accept_exact (s x y : UInt32) (a c : Bool) :
    Policy.Accept s x y a c = pure (accept s x y a c) := by
  rfl

theorem advance_exact (s : UInt32) (ok : Bool) :
    Policy.Advance s ok = pure (advance s ok) := by cases ok <;> rfl

theorem balance_exact (x y : UInt32) (charge : Bool) :
    Policy.Balance x y charge = pure (balance x y charge) := by cases charge <;> rfl

def extracted (i : Input) : GoM Output := do
  let ok ← Policy.Accept i.state i.requested i.remaining i.auth i.commit
  let next ← Policy.Advance i.state ok
  let left ← Policy.Balance i.requested i.remaining (ok && !i.commit)
  return ⟨ok, next, left⟩

theorem step_exact (i : Input) : extracted i = pure (step i) := by
  unfold extracted
  simp only [accept_exact, advance_exact, balance_exact]
  rfl

#print axioms accept_exact
#print axioms advance_exact
#print axioms balance_exact
#print axioms step_exact
