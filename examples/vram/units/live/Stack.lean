import Memory
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
abbrev pushed (caller : FrameState) (b i : Nat) (ls : List LocalSlot) (cm : CallerMemory) (m : MemoryState) :=
  stackStateV2 [callFrameV2 5 b i ls (some ⟨58,[]⟩) (some 19),caller] cm m
noncomputable abbrev returned (caller : FrameState) (cm : CallerMemory) (n b a r : Nat) (m : MemoryState) :=
  pushed caller 6 1 [.immediate (some (.scalar (word r))),slot n,slot b,slot a,.dead,.dead,.dead,.immediate none,.immediate none,.dead,.dead,.dead,.dead,.dead] cm m
variable (caller : FrameState)
abbrev em := LocalSlot.immediate none
abbrev dd := LocalSlot.dead
noncomputable abbrev beginAt (cm : CallerMemory) (n b a : Nat) :=
  pushed caller 0 0 [em,slot n,slot b,slot a,dd,dd,dd,em,em,dd,dd,dd,dd,dd] cm (entryMemoryWithCaller cm)
noncomputable abbrev after (cm : CallerMemory) (n b a k : Nat) :=
  pushed caller 3 0 [em,slot n,slot b,slot a,
    .immediate (some (.optionVal (some (.scalar (word k))))),dd,dd,em,em,dd,dd,dd,dd,dd] cm (entryMemoryWithCaller cm)

theorem leading (cm : CallerMemory) {n b a : Nat} (hb : b ≤ limit) (ha : a ≤ limit) :
    RunsToV2 program (beginAt caller cm n b a)
      (pushed caller 1 0 [em,slot n,slot b,slot a,.immediate (some (Spec.quotient a b)),
         em,em,em,em,dd,dd,dd,dd,dd] cm (entryMemoryWithCaller cm)) := by
  exact RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ ha) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hb) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := [caller]) rfl rfl rfl rfl rfl rfl rfl rfl
      (checked (entryMemoryWithCaller cm) ha hb)
      (writePlaceV2_immediate_ok (quotient_ok b ha) rfl rfl)) <| .refl _

theorem zeroEnd {cm : CallerMemory}
    {n a : Nat} (hn : n ≤ limit) (ha : a ≤ limit) :
    RunsToV2 program (beginAt caller cm n 0 a) (returned caller cm n 0 a n (entryMemoryWithCaller cm)) := by
  refine runsToV2_trans (leading caller cm (b:=0) (by decide) ha) ?_
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) (v := .scalar ⟨.isize,true,BitVec.ofNat 128 0⟩) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_scalar_callers (callers := [caller]) (sv := ⟨.isize,true,BitVec.ofNat 128 0⟩) (target := 2) rfl rfl rfl rfl rfl rfl rfl) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hn) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
     .refl _

theorem someStart (cm : CallerMemory) {n b a : Nat} (hb : b ≤ limit) (ha : a ≤ limit) (nz : b ≠ 0) :
    RunsToV2 program (beginAt caller cm n b a) (after caller cm n b a (a/b)) := by
  refine runsToV2_trans (leading caller cm hb ha) ?_
  simp only [Spec.quotient, ite_eq_right (fun e => False.elim (nz e))]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) (v := .scalar ⟨.isize,true,BitVec.ofNat 128 1⟩) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_scalar_callers (callers := [caller]) (sv := ⟨.isize,true,BitVec.ofNat 128 1⟩) (target := 3) rfl rfl rfl rfl rfl rfl rfl) <| .refl _

theorem binary_ok {ts : List MirTy} {l l1 l2 : List LocalSlot} {m : MemoryState}
    {x y : Operand} {a b res : Val} {op : BinOp} {vs : List VTableDesc} {dst : MirTy}
    (hn : op = .eq ∨ op = .div ∨ op = .sub ∨ op = .lt ∨ op = .le ∨ op = .ne)
    (hx : evalPrimitiveOperandV2 ts l m x = .ok (a,l1,m))
    (hy : evalPrimitiveOperandV2 ts l1 m y = .ok (b,l2,m))
    (h : evalBinOp op a b = .ok res) :
    evalRvalueV2 ts l m dst (.binaryOp op x y) vs = .ok (res,l2,m) := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [evalRvalueV2]; rw [hx]; dsimp only; rw [hy]; dsimp only; rw [h])
theorem ltok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    evalBinOp .lt (.scalar (word a)) (.scalar (word b)) = .ok (.bool (decide (a < b))) := by
  change Except.ok (Val.bool (decide (decodeScalar (word a) < decodeScalar (word b)))) = _
  rw [decode a ha,decode b hb]; simp

noncomputable abbrev cmp (cm : CallerMemory) (n b a k : Nat) (p : Bool) :=
  pushed caller 3 8 [em,slot n,slot b,slot a,.indirect (start cm),dd,dd,em,em,dd,
    .immediate (some (.ptr (addr cm))),.immediate (some (.bool p)),em,em] cm (mem cm (pack k))

theorem compared (cm : CallerMemory) {n b a k : Nat} (hn : n ≤ limit) (hk : k ≤ limit) :
    RunsToV2 program (after caller cm n b a k) (cmp caller cm n b a k (decide (k < n))) := by
  exact RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl (borrow cm hk rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl (deref cm hk rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ hk) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hn) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (ltok hk hn))
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <| .refl _

noncomputable abbrev ending (cm : CallerMemory) (n b a k r : Nat) :=
  pushed caller 6 0 [slot r,slot n,slot b,slot a,.indirect (start cm),dd,dd,em,em,dd,dd,dd,dd,dd] cm (mem cm (pack k))

theorem finalStep {cm : CallerMemory}
    {n b a k r : Nat} :
    RunsToV2 program (ending caller cm n b a k r) (returned caller cm n b a r (gone cm k)) := by
  exact RunsToV2.step (evalStepV2_storageDead_callers (callers := [caller]) rfl rfl rfl rfl rfl rfl (free cm k)) <|
     .refl _

theorem finish {cm : CallerMemory}
    {n b a k : Nat} (hn : n ≤ limit) (hk : k ≤ limit) :
    RunsToV2 program (after caller cm n b a k) (returned caller cm n b a (min n k) (gone cm k)) := by
  refine runsToV2_trans (compared caller cm hn hk) ?_
  by_cases h : k < n
  · rw [decide_eq_true h, Nat.min_eq_right (Nat.le_of_lt h)]
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl (again cm hk rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ hk) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hk) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| finalStep caller
  · rw [decide_eq_false h, Nat.min_eq_left (Nat.le_of_not_gt h)]
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := [caller]) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hn) rfl rfl)) <|
      RunsToV2.step rfl <| finalStep caller


noncomputable def later (cm : CallerMemory) (b a : Nat) :=
  if b = 0 then entryMemoryWithCaller cm else gone cm (a/b)

theorem moved (cm : CallerMemory) {n b a : Nat} (hn : n ≤ limit) (hb : b ≤ limit) (ha : a ≤ limit) :
    RunsToV2 program (beginAt caller cm n b a)
      (returned caller cm n b a (Spec.layers n b a) (later cm b a)) := by
  by_cases z : b = 0
  · subst b
    exact zeroEnd caller hn ha
  · simp only [Spec.layers, later, ite_eq_right (fun e => False.elim (z e))]
    exact runsToV2_trans (someStart caller cm hb ha z)
      (finish caller hn (Nat.le_trans (Nat.div_le_self a b) ha))
end Proof
