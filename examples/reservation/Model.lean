import Rules
structure Input where
  state : UInt32
  requested : UInt32
  remaining : UInt32
  auth : Bool
  commit : Bool

structure Output where
  accepted : Bool
  state : UInt32
  remaining : UInt32
  deriving DecidableEq

def accept (s x y : UInt32) (a c : Bool) :=
  acceptRule (fun a b => decide (a = b)) (fun a b => decide (a < b)) (fun a b => decide (a ≤ b))
    (· && ·) (· || ·) (!·) 0 1 s x y a c

def advance (s : UInt32) (ok : Bool) := advanceRule cond (· + ·) 1 s ok
def balance (x y : UInt32) (charge : Bool) := balanceRule cond (· - ·) x y charge

def step (i : Input) : Output :=
  let ok := accept i.state i.requested i.remaining i.auth i.commit
  ⟨ok, advance i.state ok, balance i.requested i.remaining (ok && !i.commit)⟩

theorem rejected (i : Input) (h : (step i).accepted = false) :
    step i = ⟨false, i.state, i.remaining⟩ := by
  change accept _ _ _ _ _ = false at h
  unfold step
  rw [h]
  rfl

theorem reserve (s x y : UInt32) (a : Bool) (h : (step ⟨s,x,y,a,false⟩).accepted = true) :
    s = 0 ∧ a = true ∧ 0 < x ∧ x ≤ y ∧
    (step ⟨s,x,y,a,false⟩).state = 1 ∧
    (step ⟨s,x,y,a,false⟩).remaining.toNat + x.toNat = y.toNat := by
  change accept s x y a false = true at h
  have ok := h
  simp [accept, acceptRule] at h
  unfold step
  dsimp only
  rw [ok]
  change _ ∧ _ ∧ _ ∧ _ ∧ s + 1 = 1 ∧ (y - x).toNat + x.toNat = y.toNat
  rcases h with ⟨⟨⟨rfl, rfl⟩, pos⟩, bound⟩
  exact ⟨rfl, rfl, pos, bound, rfl, by rw [UInt32.toNat_sub_of_le _ _ bound]; exact Nat.sub_add_cancel bound⟩

theorem terminal (x y : UInt32) (a c : Bool) :
    step ⟨2,x,y,a,c⟩ = ⟨false,2,y⟩ := by
  apply rejected
  rfl

theorem once (s x y : UInt32) (a : Bool) (h : (step ⟨s,x,y,a,false⟩).accepted = true)
    (z : UInt32) (b : Bool) :
    let o := step ⟨s,x,y,a,false⟩
    (step ⟨o.state,z,o.remaining,b,false⟩).accepted = false := by
  dsimp only
  rw [(reserve s x y a h).2.2.2.2.1]
  rfl

theorem confirm (s x y : UInt32) (a : Bool) :
    (step ⟨s,x,y,a,true⟩).accepted = true ↔ s = 1 := by
  simp [step, accept, acceptRule]

example : step ⟨0,1,1,true,false⟩ = ⟨true,1,0⟩ := by decide
example : step ⟨0,2,1,true,false⟩ = ⟨false,0,1⟩ := by decide
example : step ⟨1,1,0,false,true⟩ = ⟨true,2,0⟩ := by decide
#print axioms rejected
#print axioms reserve
#print axioms terminal
#print axioms once
#print axioms confirm

theorem unknown (s x y : UInt32) (a c : Bool) (h : 2 < s) :
    step ⟨s,x,y,a,c⟩ = ⟨false,s,y⟩ := by
  apply rejected
  have h0 : s ≠ 0 := by intro e; subst s; revert h; decide
  have h1 : s ≠ 1 := by intro e; subst s; revert h; decide
  simp [step, accept, acceptRule, h0, h1]

theorem close (x y : UInt32) (a : Bool) :
    step ⟨1,x,y,a,true⟩ = ⟨true,2,y⟩ := by rfl

#print axioms unknown
#print axioms close
