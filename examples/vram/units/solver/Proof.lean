prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Int.Lemmas
import Init.Omega
import Expected
import Anneal.MirWp.ProofErgonomics
import Anneal.MirWp.Scalars
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.SoundnessHelpers
import Trusted.MirSemantics.CoreContracts
open Trusted.MirAst Trusted.MirSemantics
namespace Word64

abbrev limit : Nat := 18446744073709551615
def word (n : Nat) : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 n⟩

theorem trunc (n : Nat) (h : n < 2^128) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 (n % 2^64) := by
  change BitVec.ofNat 128 (BitVec.ofNat 64 ((BitVec.ofNat 128 n).toNat >>> 0)).toNat = _
  simp [Nat.mod_eq_of_lt h]

theorem sat (z : Int) :
    saturateScalar .isize false z = .ok (word (min limit z.toNat)) := by
  unfold saturateScalar truncateScalarWithHostOverflow truncateScalar intHostOverflow
  cases z with
  | negSucc n => simp; rfl
  | ofNat n =>
    have raw : bvOfInt 128 (.ofNat n) = BitVec.ofNat 128 n := by
      change BitVec.ofNat 128 (n % 2^128) = _
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_mod]
    simp only [raw, Bool.false_eq_true, ite_false]
    by_cases big : (340282366920938463463374607431768211456:Int) ≤ (n:Int)
    · simp [Int.not_lt.mpr (Int.natCast_nonneg n), big, Nat.min_eq_left (show limit ≤ n by unfold limit; omega)]
      rfl
    · have h : n < 2^128 := by omega
      rw [trunc n h]
      by_cases small : n < 2^64
      · simp [Int.not_lt.mpr (Int.natCast_nonneg n), big, Nat.mod_eq_of_lt small, Nat.min_eq_right (show n ≤ limit by unfold limit; omega), word]
      · have ne : BitVec.ofNat 128 (n % 2^64) ≠ BitVec.ofNat 128 n := by
          intro he
          have he' := congrArg BitVec.toNat he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at he'
          omega
        simp [Int.not_lt.mpr (Int.natCast_nonneg n), big, ne, Nat.min_eq_left (show limit ≤ n by unfold limit; omega)]
        rfl

theorem decode (n : Nat) (h : n ≤ limit) : decodeScalar (word n) = (n : Int) := by
  change Int.ofNat (truncateBits .isize (BitVec.ofNat 128 n)).toNat = _
  unfold limit at h
  rw [trunc n (by omega), Nat.mod_eq_of_lt (by omega : n < 2^64)]
  simp [Nat.mod_eq_of_lt (show n < 2^128 by omega)]

abbrev ty := MirTy.int .isize false
noncomputable def call (m : MemoryState) (op : CoreCallOp) (a b : Nat) :=
  execCoreContractOpInfallible m op [(ty, .scalar (word a)), (ty, .scalar (word b))] ty

theorem sub (m : MemoryState) (a b : Nat) (ha : a ≤ limit) (hb : b ≤ limit) :
    call m (.numSaturatingSub .isize false) a b = .ok (.scalar (word (a-b)), m) := by
  change (match saturateScalar .isize false (decodeScalar (word a) - decodeScalar (word b)) with
          | .error k => Except.error k
          | .ok sv => Except.ok (Val.scalar sv, m)) = _
  rw [decode a ha, decode b hb, sat]
  have eq : min limit ((a:Int) - b).toNat = a - b := by omega
  rw [eq]

theorem add (m : MemoryState) (a b : Nat) (ha : a ≤ limit) (hb : b ≤ limit) :
    call m (.numSaturatingAdd .isize false) a b = .ok (.scalar (word (min limit (a + b))), m) := by
  change (match saturateScalar .isize false (decodeScalar (word a) + decodeScalar (word b)) with
          | .error k => Except.error k
          | .ok sv => Except.ok (Val.scalar sv, m)) = _
  rw [decode a ha, decode b hb, sat]
  rfl

theorem mul (m : MemoryState) (a b : Nat) (ha : a ≤ limit) (hb : b ≤ limit) :
    call m (.numSaturatingMul .isize false) a b = .ok (.scalar (word (min limit (a * b))), m) := by
  change (match saturateScalar .isize false (decodeScalar (word a) * decodeScalar (word b)) with
          | .error k => Except.error k
          | .ok sv => Except.ok (Val.scalar sv, m)) = _
  rw [decode a ha, decode b hb, sat]
  rfl

end Word64
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured
set_option maxHeartbeats 4000000
theorem unpack {v : Val} (h : checkValV2 v ty = true) :
    ∃ a : Nat, v = .scalar (word a) ∧ a ≤ limit := by
  obtain ⟨⟨w,s,b⟩,rfl,rfl,rfl,hw⟩ := checkValV2_int_inv h
  have he : truncateBits .isize b = b := eq_of_beq hw
  refine ⟨b.toNat, by simp [word], ?_⟩
  have h' := congrArg BitVec.toNat he
  rw [← (show BitVec.ofNat 128 b.toNat = b by simp), trunc _ b.isLt] at h'
  unfold limit
  simp only [BitVec.toNat_ofNat] at h'
  omega

theorem chk (n : Nat) (h : n ≤ limit) : checkValV2 (.scalar (word n)) ty = true := by
  have t : (word n).wf = true := by
    change (truncateBits .isize (BitVec.ofNat 128 n) == BitVec.ofNat 128 n) = true
    unfold limit at h
    rw [trunc n (by omega), Nat.mod_eq_of_lt (by omega : n < 2^64)]
    simp
  dsimp only [checkValV2, checkVal, Val.ty?]
  rw [t]
  rfl

abbrev slot (n : Nat) := LocalSlot.immediate (some (.scalar (word n)))
theorem tag_inv {v : Val} {e : EnumTy} (h : checkValV2 v (.enum e) = true) :
    ∃ i : Fin e.discriminants.length, v = .enumVal e i.val := by
  apply And.right (a := enumAdmitted e = true)
  apply checkVal_enum_iff.mp
  cases v with
  | enumVal _ _ => exact h
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

theorem pairchk {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    checkValV2List [.scalar (word a), .scalar (word b)] [ty, ty] = true := by
  change (checkValV2 _ ty && (checkValV2 _ ty && true)) = true
  rw [chk a ha, chk b hb]; rfl

theorem vbits (n : Nat) (h : n ≤ limit) : (word n).bits.toNat = n := by
  unfold limit at h
  simp [word, Nat.mod_eq_of_lt (show n < 2^128 by omega)]

theorem binary_ok {ts : List MirTy} {l l1 l2 : List LocalSlot} {m : MemoryState}
    {x y : Operand} {a b res : Val} {op : BinOp} {vs : List VTableDesc} {dst : MirTy}
    (hn : op = .eq ∨ op = .div ∨ op = .sub ∨ op = .lt ∨ op = .le ∨ op = .ne)
    (hx : evalPrimitiveOperandV2 ts l m x = .ok (a,l1,m))
    (hy : evalPrimitiveOperandV2 ts l1 m y = .ok (b,l2,m))
    (h : evalBinOp op a b = .ok res) :
    evalRvalueV2 ts l m dst (.binaryOp op x y) vs = .ok (res,l2,m) := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [evalRvalueV2]; rw [hx]; dsimp only; rw [hy]; dsimp only; rw [h])

set_option maxRecDepth 5000
theorem divok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) (hne : b ≠ 0) :
    evalBinOp .div (.scalar (word a)) (.scalar (word b)) = .ok (.scalar (word (a/b))) := by
  change evalArithOp .div .isize false (decodeScalar (word a)) (decodeScalar (word b)) = _
  rw [decode a ha, decode b hb]
  have ne : ((b:Int) == 0) = false := by simp [hne]
  have ht := Nat.div_le_self a b
  unfold limit at ha
  have raw : bvOfInt 128 (intTdiv (a:Int) (b:Int)) = BitVec.ofNat 128 (a/b) := by
    change BitVec.ofNat 128 ((a/b) % 2^128) = _
    rw [Nat.mod_eq_of_lt (by omega : a/b < 2^128)]
  dsimp only [evalArithOp, truncateScalar]
  rw [ne]
  rw [raw, trunc _ (by omega), Nat.mod_eq_of_lt (by omega : a/b < 2^64)]
  simp only [Bool.false_eq_true, Bool.and_false, Bool.false_and, ite_false, BinOp.isUnchecked, BinOp.isOverflowing]
  rfl

theorem minok (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    execCoreCallWithMemOutcome m (.cmpMin .isize false) [(ty,.scalar (word a)),(ty,.scalar (word b))] ty =
      .ok (.scalar (word (min a b))) m := by
  change CoreCallOutcome.ofExcept (if decide (decodeScalar (word a) ≤ decodeScalar (word b))
    then Except.ok (Val.scalar (word a),m) else Except.ok (Val.scalar (word b),m)) = _
  rw [decode a ha,decode b hb]
  by_cases h : a ≤ b
  · simp [h, Nat.min_eq_left h]; rfl
  · simp [h, Nat.min_eq_right (show b ≤ a by omega)]; rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
theorem subok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) (le : b ≤ a) :
    evalBinOp .sub (.scalar (word a)) (.scalar (word b)) = .ok (.scalar (word (a-b))) := by
  have ha' : (word a).bits.toNat < intWidthModulus .isize := by
    rw [vbits a ha]; change a < 2^64; unfold limit at ha; omega
  have hb' : (word b).bits.toNat < intWidthModulus .isize := by
    rw [vbits b hb]; change b < 2^64; unfold limit at hb; omega
  have hs := evalBinOp_sub_unsigned_eq .isize ha' hb'
  rw [vbits a ha,vbits b hb] at hs
  have he : Nat.mod (a + (intWidthModulus .isize - b)) (intWidthModulus .isize) = a-b := by
    change (a + (2^64-b)) % 2^64 = _
    unfold limit at ha hb
    omega
  rw [he] at hs
  exact hs

theorem leok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    evalBinOp .le (.scalar (word a)) (.scalar (word b)) = .ok (.bool (decide (a ≤ b))) := by
  change Except.ok (Val.bool (decide (decodeScalar (word a) ≤ decodeScalar (word b)))) = _
  rw [decode a ha,decode b hb]; simp

theorem ltok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    evalBinOp .lt (.scalar (word a)) (.scalar (word b)) = .ok (.bool (decide (a < b))) := by
  change Except.ok (Val.bool (decide (decodeScalar (word a) < decodeScalar (word b)))) = _
  rw [decode a ha,decode b hb]; simp

abbrev bs (b : Bool) := LocalSlot.immediate (some (.bool b))
abbrev em := LocalSlot.immediate none
abbrev dd := LocalSlot.dead

end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
abbrev ctxF (i b s : Nat) (l : List LocalSlot) (dst : Option Place) (t : Option Nat)
    (fs : List FrameState) (cm : CallerMemory) (m : MemoryState) :=
  stackStateV2 (callFrameV2 i b s l dst t :: fs) cm m

theorem room_trace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    RunsToV2 (entryProgForBody program e)
      (ctxF 4 0 0 [em,slot a,slot b,dd,dd,dd,dd,dd] dst t fs cm m)
      (ctxF 4 3 1 [slot (b-a),slot a,slot b,dd,dd,dd,dd,dd] dst t fs cm m) := by
  cases fs <;> (
  have cmp := leok ha hb
  by_cases h : a ≤ b
  · rw [decide_eq_true h] at cmp
    exact RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk a ha) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk b hb) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl
        (binary_ok (by simp) rfl rfl cmp) (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk b hb) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk a ha) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl
        (binary_ok (by simp) rfl rfl (subok hb ha h))
        (writePlaceDestV2_immediate_ok (chk _ (by omega)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| (RunsToV2.refl _)
  · rw [decide_eq_false h] at cmp
    rw [show b-a = 0 by omega]
    exact RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk a ha) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk b hb) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl
        (binary_ok (by simp) rfl rfl cmp) (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| (RunsToV2.refl _)
  )

theorem sat_trace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    RunsToV2 (entryProgForBody program e)
      (ctxF 1 0 0 [em,slot a,slot b,dd,dd,dd,dd] dst t fs cm m)
      (ctxF 1 1 4 [slot (min limit (a+b)),slot a,slot b,dd,dd,dd,dd] dst t fs cm m) := by
  have hc : limit-a ≤ limit := by omega
  have hd : limit-a-b ≤ limit := by omega
  have matchesArgs : checkArgsMatchV2 [.scalar (word b),.scalar (word (limit-a))] [ty,ty] = true := by
    simp [checkArgsMatchV2, chk _ hb, chk _ hc]
  let f := callFrameV2 1 0 8 [em,slot a,slot b,em,em,em,dd] dst t
  rw [show min limit (a+b) = limit-(limit-a-b) by omega]
  cases fs <;> (
    refine RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ hb) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ ha) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl
        (binary_ok (by simp) rfl rfl (subok (Nat.le_refl limit) ha ha))
        (writePlaceDestV2_immediate_ok (chk _ hc) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_call_ok_imm (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl matchesArgs rfl rfl rfl rfl rfl rfl) ?_
    refine runsToV2_trans (room_trace e (some ⟨3,[]⟩) (some 1) (f::_) cm m hb hc) ?_
    exact RunsToV2.step (evalStepV2_return_call_ok (rest := _) rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (writePlaceV2_immediate_ok (chk _ hd) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl
        (binary_ok (by simp) rfl rfl (subok (Nat.le_refl limit) hd hd))
        (writePlaceDestV2_immediate_ok (chk (limit-(limit-a-b)) (by omega)) rfl rfl)) <|
      RunsToV2.step rfl <| .refl _
  )

theorem le_trace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    RunsToV2 (entryProgForBody program e)
      (ctxF 2 0 0 [em,slot a,slot b,dd,dd] dst t fs cm m)
      (ctxF 2 0 7 [bs (decide (a ≤ b)),slot a,slot b,dd,dd] dst t fs cm m) := by
  cases fs <;> (
    exact RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ ha) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ hb) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl
        (binary_ok (by simp) rfl rfl (leok ha hb))
        (writePlaceDestV2_immediate_ok (checkValV2_bool_iff.mpr ⟨_,rfl⟩) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem lt_trace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    RunsToV2 (entryProgForBody program e)
      (ctxF 3 0 0 [em,slot a,slot b,dd,dd] dst t fs cm m)
      (ctxF 3 0 7 [bs (decide (a < b)),slot a,slot b,dd,dd] dst t fs cm m) := by
  cases fs <;> (
    exact RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ ha) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ hb) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl
        (binary_ok (by simp) rfl rfl (ltok ha hb))
        (writePlaceDestV2_immediate_ok (checkValV2_bool_iff.mpr ⟨_,rfl⟩) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem entry1 (q : Query) (hv : ValidEntryArgsV2 body_1 q) :
    WellFormedV2 (entryProgForBody program 1) q := by
  let ctx : BodyCtx := ⟨program,1,body_1⟩
  have hi := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc : checkArgsMatchV2 q.args [ty,ty] = true := hv.2.1
  obtain ⟨_,_,e1,h1,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨_,_,e2,h2,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a,rfl,ha⟩ := unpack h1
  obtain ⟨b,rfl,hb⟩ := unpack h2
  rw [e1,e2,checkArgsMatchV2_nil_iff.mp hc] at hi
  let cm := q.callerMem
  have hr := sat_trace 1 none none [] cm (entryMemoryWithCaller cm) ha hb
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.scalar (word (min limit (a+b))),cm⟩) hi
    (runsToV2_runsV2 hr (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

theorem entry2 (q : Query) (hv : ValidEntryArgsV2 body_2 q) :
    WellFormedV2 (entryProgForBody program 2) q := by
  let ctx : BodyCtx := ⟨program,2,body_2⟩
  have hi := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc : checkArgsMatchV2 q.args [ty,ty] = true := hv.2.1
  obtain ⟨_,_,e1,h1,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨_,_,e2,h2,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a,rfl,ha⟩ := unpack h1
  obtain ⟨b,rfl,hb⟩ := unpack h2
  rw [e1,e2,checkArgsMatchV2_nil_iff.mp hc] at hi
  let cm := q.callerMem
  have hr := le_trace 2 none none [] cm (entryMemoryWithCaller cm) ha hb
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.bool (decide (a ≤ b)),cm⟩) hi
    (runsToV2_runsV2 hr (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

theorem entry3 (q : Query) (hv : ValidEntryArgsV2 body_3 q) :
    WellFormedV2 (entryProgForBody program 3) q := by
  let ctx : BodyCtx := ⟨program,3,body_3⟩
  have hi := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc : checkArgsMatchV2 q.args [ty,ty] = true := hv.2.1
  obtain ⟨_,_,e1,h1,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨_,_,e2,h2,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a,rfl,ha⟩ := unpack h1
  obtain ⟨b,rfl,hb⟩ := unpack h2
  rw [e1,e2,checkArgsMatchV2_nil_iff.mp hc] at hi
  let cm := q.callerMem
  have hr := lt_trace 3 none none [] cm (entryMemoryWithCaller cm) ha hb
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.bool (decide (a < b)),cm⟩) hi
    (runsToV2_runsV2 hr (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

theorem entry4 (q : Query) (hv : ValidEntryArgsV2 body_4 q) :
    WellFormedV2 (entryProgForBody program 4) q := by
  let ctx : BodyCtx := ⟨program,4,body_4⟩
  have hi := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc : checkArgsMatchV2 q.args [ty,ty] = true := hv.2.1
  obtain ⟨_,_,e1,h1,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨_,_,e2,h2,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a,rfl,ha⟩ := unpack h1
  obtain ⟨b,rfl,hb⟩ := unpack h2
  rw [e1,e2,checkArgsMatchV2_nil_iff.mp hc] at hi
  let cm := q.callerMem
  have hr := room_trace 4 none none [] cm (entryMemoryWithCaller cm) ha hb
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.scalar (word (b-a)),cm⟩) hi
    (runsToV2_runsV2 hr (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 16000000
theorem eqok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    evalBinOp .eq (.scalar (word a)) (.scalar (word b)) = .ok (.bool (decide (a = b))) := by
  change Except.ok (Val.bool (decodeScalar (word a) == decodeScalar (word b))) = _
  rw [decode a ha,decode b hb]; by_cases h : a = b <;> simp [h] <;> omega
theorem neok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    evalBinOp .ne (.scalar (word a)) (.scalar (word b)) = .ok (.bool (decide (a ≠ b))) := by
  change Except.ok (Val.bool (decodeScalar (word a) != decodeScalar (word b))) = _
  rw [decode a ha,decode b hb]; by_cases h : a = b <;> simp [h] <;> omega
theorem mulok (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    execCoreCallWithMemOutcome m (.numSaturatingMul .isize false)
      [(ty,.scalar (word a)),(ty,.scalar (word b))] ty = .ok (.scalar (word (Spec.sat (a*b)))) m := by
  change CoreCallOutcome.ofExcept (call m (.numSaturatingMul .isize false) a b) = _
  rw [Word64.mul m a b ha hb]; rfl

theorem othermode {a : Nat} (ha : a ≤ limit) (big : 2 < a) :
    evalSwitchBranches .isize (word a).bits 1 [(0#128,4),(1#128,3),(2#128,2)] = .ok 1 := by
  have h : ∀ k : Nat, k ≤ 2 →
      (truncateBits .isize (word a).bits == truncateBits .isize (word k).bits) = false := by
    intro k hk
    apply beq_eq_false_iff_ne.mpr
    intro he
    have he' := congrArg BitVec.toNat he
    unfold word at he'
    unfold limit at ha
    rw [trunc _ (by omega),trunc k (by omega),BitVec.toNat_ofNat, BitVec.toNat_ofNat] at he'
    omega
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  change (if (truncateBits .isize (word a).bits == truncateBits .isize (word 0).bits)
    then Except.ok 4 else (if (truncateBits .isize (word a).bits == truncateBits .isize (word 1).bits)
    then Except.ok 3 else (if (truncateBits .isize (word a).bits == truncateBits .isize (word 2).bits)
    then Except.ok 2 else Except.ok 1))) = _
  rw [h0,h1,h2]; rfl

theorem both_ok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    checkArgsMatchV2 [.scalar (word a),.scalar (word b)] [ty,ty] = true := by
  simp [checkArgsMatchV2, chk _ ha, chk _ hb]
theorem cap_ok (a : Nat) : Spec.sat a ≤ limit := Nat.min_le_left _ _
theorem bool_ok (v : Bool) : checkValV2 (.bool v) .bool = true :=
  checkValV2_bool_iff.mpr ⟨v,rfl⟩

end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
abbrev unitS := LocalSlot.immediate (some .unit)
structure Bounds (x : Input) : Prop where
  free : x.free ≤ limit
  fixed : x.fixed ≤ limit
  layers : x.layers ≤ limit
  price : x.price ≤ limit
  head : x.head ≤ limit
  proxy : x.proxy ≤ limit
  fp : x.fp ≤ limit
  int8 : x.int8 ≤ limit
  nv : x.nv ≤ limit
  basin : x.basin ≤ limit
  scratch : x.scratch ≤ limit
  reserve : x.reserve ≤ limit
  ctx : x.ctx ≤ limit
  seq : x.seq ≤ limit
  mode : x.mode ≤ limit

theorem rate_le {x : Input} (h : Bounds x) : rate x ≤ limit := by
  unfold rate; split; exact h.fp
  split; exact h.int8
  split; exact h.nv
  exact h.basin
theorem units_le {x : Input} (h : Bounds x) : units x ≤ limit := by
  unfold units; split; exact h.seq
  exact cap_ok _
theorem layer_le (x : Input) : count x ≤ x.layers := by
  unfold count; split; exact Nat.le_refl _
  exact Nat.min_le_left _ _
noncomputable def at0 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 0 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at5 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 5 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at19 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 19 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at27 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 27 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,unitS,bs (decide (full x ≤ x.free)),em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at29 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 29 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,unitS,em,em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at33 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 33 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at36 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 36 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,em,slot (base x),slot (if host x then x.proxy else x.head),em,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at38 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 38 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (floorBytes x),dd,dd,dd,unitS,bs (decide (x.free < floorBytes x)),em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at40 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 40 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (floorBytes x),dd,dd,dd,unitS,em,em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at46 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 46 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,dd,dd,dd,em,dd,dd,slot (count x),em,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))
noncomputable def at48 (x : Input) (cm : CallerMemory) := (stateV2 (frameV2 0 48 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,dd,dd,dd,em,dd,dd,slot (count x),dd,dd,dd,dd,dd,dd,dd,dd,em,slot (count x),slot (x.layers - count x),dd,dd,slot (if host x then 1 else 0),dd,slot x.mode,slot (Spec.sat (floorBytes x + Spec.sat (count x * x.price))),em,em,dd,dd]) cm (entryMemoryWithCaller cm))

end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

theorem castHost {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {z : Operand} {vs : List VTableDesc} (b : Bool)
    (h : evalOperandToSlotV2 ts l m z = .ok (.bool, some (.bool b),l1,m)) :
    evalRvalueV2 ts l m ty (.cast .intToInt z ty) vs =
      .ok (.scalar (word (if b then 1 else 0)),l1,m) := by
  cases b <;> (dsimp only [evalRvalueV2]; rw [h]; rfl)

theorem valid0 {a : Nat} {b : Nat} {c : Nat} {d : Nat} {e : Nat} (ha : a ≤ limit) (hb : b ≤ limit) (hc : c ≤ limit) (hd : d ≤ limit) (he : e ≤ limit) :
    checkValV2 (.adtVal 0 (.tuple [.scalar (word a),.scalar (word b),.scalar (word c),.scalar (word d),.scalar (word e)])) ty_3 = true := by
  change (checkValV2 (.scalar (word a)) ty && (checkValV2 (.scalar (word b)) ty && (checkValV2 (.scalar (word c)) ty && (checkValV2 (.scalar (word d)) ty && (checkValV2 (.scalar (word e)) ty && true))))) = true
  rw [chk a ha, chk b hb, chk c hc, chk d hd, chk e he]; rfl

theorem adt0 {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {vs : List VTableDesc} {a : Nat} {b : Nat} {c : Nat} {d : Nat} {e : Nat}
    (h : evalArgOperandsV2 ts l m ops = .ok ([(ty,.scalar (word a)),(ty,.scalar (word b)),(ty,.scalar (word c)),(ty,.scalar (word d)),(ty,.scalar (word e))],l1,m))
    (ha : a ≤ limit) (hb : b ≤ limit) (hc : c ≤ limit) (hd : d ≤ limit) (he : e ≤ limit) :
    evalRvalueV2 ts l m ty_3 (.aggregateAdtEnum ty_3 0 ops) vs =
      .ok (.adtVal 0 (.tuple [.scalar (word a),.scalar (word b),.scalar (word c),.scalar (word d),.scalar (word e)]),l1,m) := by
  have ok : checkValV2List [.scalar (word a),.scalar (word b),.scalar (word c),.scalar (word d),.scalar (word e)] [ty,ty,ty,ty,ty] = true := by
    change (checkValV2 (.scalar (word a)) ty && (checkValV2 (.scalar (word b)) ty && (checkValV2 (.scalar (word c)) ty && (checkValV2 (.scalar (word d)) ty && (checkValV2 (.scalar (word e)) ty && true))))) = true
    rw [chk a ha, chk b hb, chk c hc, chk d hd, chk e he]; rfl
  unfold evalRvalueV2
  dsimp only
  rw [h]
  dsimp only [argValues]
  change (if (!true || !checkValV2List [.scalar (word a),.scalar (word b),.scalar (word c),.scalar (word d),.scalar (word e)] [ty,ty,ty,ty,ty]) then
    Except.error FaultKind.unsupported else Except.ok (Val.adtVal 0 (.tuple [.scalar (word a),.scalar (word b),.scalar (word c),.scalar (word d),.scalar (word e)]),l1,m)) = _
  rw [ok]
  rfl

theorem valid1 {a : Nat} {b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    checkValV2 (.adtVal 1 (.tuple [.scalar (word a),.scalar (word b)])) ty_3 = true := by
  change (checkValV2 (.scalar (word a)) ty && (checkValV2 (.scalar (word b)) ty && true)) = true
  rw [chk a ha, chk b hb]; rfl

theorem adt1 {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {vs : List VTableDesc} {a : Nat} {b : Nat}
    (h : evalArgOperandsV2 ts l m ops = .ok ([(ty,.scalar (word a)),(ty,.scalar (word b))],l1,m))
    (ha : a ≤ limit) (hb : b ≤ limit) :
    evalRvalueV2 ts l m ty_3 (.aggregateAdtEnum ty_3 1 ops) vs =
      .ok (.adtVal 1 (.tuple [.scalar (word a),.scalar (word b)]),l1,m) := by
  have ok : checkValV2List [.scalar (word a),.scalar (word b)] [ty,ty] = true := by
    change (checkValV2 (.scalar (word a)) ty && (checkValV2 (.scalar (word b)) ty && true)) = true
    rw [chk a ha, chk b hb]; rfl
  unfold evalRvalueV2
  dsimp only
  rw [h]
  dsimp only [argValues]
  change (if (!true || !checkValV2List [.scalar (word a),.scalar (word b)] [ty,ty]) then
    Except.error FaultKind.unsupported else Except.ok (Val.adtVal 1 (.tuple [.scalar (word a),.scalar (word b)]),l1,m)) = _
  rw [ok]
  rfl

theorem valid2 {a : Nat} (ha : a ≤ limit) :
    checkValV2 (.adtVal 2 (.tuple [.scalar (word a)])) ty_3 = true := by
  change (checkValV2 (.scalar (word a)) ty && true) = true
  rw [chk a ha]; rfl

theorem adt2 {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {vs : List VTableDesc} {a : Nat}
    (h : evalArgOperandsV2 ts l m ops = .ok ([(ty,.scalar (word a))],l1,m))
    (ha : a ≤ limit) :
    evalRvalueV2 ts l m ty_3 (.aggregateAdtEnum ty_3 2 ops) vs =
      .ok (.adtVal 2 (.tuple [.scalar (word a)]),l1,m) := by
  have ok : checkValV2List [.scalar (word a)] [ty] = true := by
    change (checkValV2 (.scalar (word a)) ty && true) = true
    rw [chk a ha]; rfl
  unfold evalRvalueV2
  dsimp only
  rw [h]
  dsimp only [argValues]
  change (if (!true || !checkValV2List [.scalar (word a)] [ty]) then
    Except.error FaultKind.unsupported else Except.ok (Val.adtVal 2 (.tuple [.scalar (word a)]),l1,m)) = _
  rw [ok]
  rfl

end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
theorem middle (x : Input) (cm : CallerMemory) (h : Bounds x)  :
    RunsToV2 program (at19 x cm) (at27 x cm) := by
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.fixed h.fixed) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (units x) (units_le h)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (rate x) (rate_le h)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (mulok (entryMemoryWithCaller cm) (units_le h) (rate_le h)) (writePlaceV2_immediate_ok (chk (Spec.sat ((units x) * (rate x))) (cap_ok ((units x) * (rate x)))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok h.fixed (cap_ok ((units x) * (rate x)))) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (sat_trace 0 (some ⟨35,[]⟩) (some 21) [_] cm (entryMemoryWithCaller cm) h.fixed (cap_ok ((units x) * (rate x)))) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 21 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,em,slot (Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))),em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) (cap_ok (x.fixed + (Spec.sat ((units x) * (rate x)))))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.scratch h.scratch) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.reserve h.reserve) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok h.scratch h.reserve) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (sat_trace 0 (some ⟨40,[]⟩) (some 22) [_] cm (entryMemoryWithCaller cm) h.scratch h.reserve) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 22 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,em,slot (Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))),dd,dd,dd,dd,slot (Spec.sat (x.scratch + x.reserve)),em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (Spec.sat (x.scratch + x.reserve)) (cap_ok (x.scratch + x.reserve))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok (cap_ok (x.fixed + (Spec.sat ((units x) * (rate x))))) (cap_ok (x.scratch + x.reserve))) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (sat_trace 0 (some ⟨34,[]⟩) (some 23) [_] cm (entryMemoryWithCaller cm) (cap_ok (x.fixed + (Spec.sat ((units x) * (rate x))))) (cap_ok (x.scratch + x.reserve))) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 23 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))),em,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) (cap_ok ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve))))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) (cap_ok ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve))))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.head h.head) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok (cap_ok ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) h.head) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (sat_trace 0 (some ⟨44,[]⟩) (some 24) [_] cm (entryMemoryWithCaller cm) (cap_ok ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) h.head) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 24 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))),dd,dd,dd,dd,dd,dd,dd,dd,em,slot (Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)),em,em,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) (cap_ok ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.layers h.layers) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.price h.price) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (mulok (entryMemoryWithCaller cm) h.layers h.price) (writePlaceV2_immediate_ok (chk (Spec.sat (x.layers * x.price)) (cap_ok (x.layers * x.price))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok (cap_ok ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) (cap_ok (x.layers * x.price))) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (sat_trace 0 (some ⟨43,[]⟩) (some 26) [_] cm (entryMemoryWithCaller cm) (cap_ok ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) (cap_ok (x.layers * x.price))) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 26 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))),dd,dd,dd,dd,dd,dd,dd,dd,slot (Spec.sat ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))),em,dd,dd,em,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (Spec.sat ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))) (cap_ok ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price))))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (Spec.sat ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))) (cap_ok ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price))))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.free h.free) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok (cap_ok ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))) h.free) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (le_trace 0 (some ⟨51,[]⟩) (some 27) [_] cm (entryMemoryWithCaller cm) (cap_ok ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))) h.free) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 27 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))),dd,dd,dd,dd,dd,dd,dd,dd,slot (Spec.sat ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))),dd,dd,dd,dd,dd,dd,unitS,bs (decide ((Spec.sat ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))) ≤ x.free)),em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (bool_ok (decide ((Spec.sat ((Spec.sat ((Spec.sat ((Spec.sat (x.fixed + (Spec.sat ((units x) * (rate x))))) + (Spec.sat (x.scratch + x.reserve)))) + x.head)) + (Spec.sat (x.layers * x.price)))) ≤ x.free))) rfl rfl)) <|
    .refl _


end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
theorem hostTest (x : Input) (cm : CallerMemory) (_h : Bounds x) (c29 : x.flist = true) :
    RunsToV2 program (at29 x cm) (at33 x cm) := by
  unfold at33; rw [show host x = false by simp [host,c29]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (bool_ok x.flist) rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_bool (target := 30) rfl rfl rfl rfl rfl rfl (by rw [c29]; rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem hostAlt (x : Input) (cm : CallerMemory) (h : Bounds x) (c29 : x.flist = false) :
    RunsToV2 program (at29 x cm) (at33 x cm) := by
  unfold at33; rw [show host x = decide (x.proxy < x.head) by simp [host,c29]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (bool_ok x.flist) rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_bool (target := 31) rfl rfl rfl rfl rfl rfl (by rw [c29]; rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.proxy h.proxy) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.head h.head) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok h.proxy h.head) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (lt_trace 0 (some ⟨58,[]⟩) (some 32) [_] cm (entryMemoryWithCaller cm) h.proxy h.head) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 32 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (decide (x.proxy < x.head)),em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (bool_ok (decide (x.proxy < x.head))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem floorTest (x : Input) (cm : CallerMemory) (h : Bounds x)  :
    RunsToV2 program (at36 x cm) (at38 x cm) := by
  exact
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok (cap_ok _) (show (if host x then x.proxy else x.head) ≤ limit by split; exact h.proxy; exact h.head)) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (sat_trace 0 (some ⟨62,[]⟩) (some 37) [_] cm (entryMemoryWithCaller cm) (cap_ok _) (show (if host x then x.proxy else x.head) ≤ limit by split; exact h.proxy; exact h.head)) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 37 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (Spec.sat ((base x) + (if host x then x.proxy else x.head))),em,em,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (Spec.sat ((base x) + (if host x then x.proxy else x.head))) (cap_ok ((base x) + (if host x then x.proxy else x.head)))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.free h.free) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (Spec.sat ((base x) + (if host x then x.proxy else x.head))) (cap_ok ((base x) + (if host x then x.proxy else x.head)))) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok h.free (cap_ok ((base x) + (if host x then x.proxy else x.head)))) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (lt_trace 0 (some ⟨67,[]⟩) (some 38) [_] cm (entryMemoryWithCaller cm) h.free (cap_ok ((base x) + (if host x then x.proxy else x.head)))) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 38 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (Spec.sat ((base x) + (if host x then x.proxy else x.head))),dd,dd,dd,unitS,bs (decide (x.free < (Spec.sat ((base x) + (if host x then x.proxy else x.head))))),em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (bool_ok (decide (x.free < (Spec.sat ((base x) + (if host x then x.proxy else x.head)))))) rfl rfl)) <|
    .refl _

theorem zeroTest (x : Input) (cm : CallerMemory) (h : Bounds x) (hz : x.price = 0) :
    RunsToV2 program (at40 x cm) (at46 x cm) := by
  have cmp74 := (eqok h.price (show 0 ≤ limit by decide))
  rw [decide_eq_true hz] at cmp74
  unfold at46; rw [show count x = x.layers by simp [count,hz]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.price h.price) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp74) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.layers h.layers) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem divTest (x : Input) (cm : CallerMemory) (h : Bounds x) (nz : x.price ≠ 0) :
    RunsToV2 program (at40 x cm) (at46 x cm) := by
  have cmp74 := (eqok h.price (show 0 ≤ limit by decide))
  rw [decide_eq_false nz] at cmp74
  have cmp82 := (eqok h.price (show 0 ≤ limit by decide))
  rw [decide_eq_false nz] at cmp82
  unfold at46; rw [show count x = min x.layers ((x.free - floorBytes x) / x.price) by simp [count,nz]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.price h.price) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp74) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.layers h.layers) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (floorBytes x) (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.free h.free) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok (cap_ok _) h.free) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (room_trace 0 (some ⟨78,[]⟩) (some 43) [_] cm (entryMemoryWithCaller cm) (cap_ok _) h.free) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 43 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,dd,dd,dd,em,dd,dd,em,em,dd,slot x.layers,em,slot (x.free - (floorBytes x)),em,em,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (x.free - (floorBytes x)) (Nat.le_trans (Nat.sub_le x.free (floorBytes x)) h.free)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.price h.price) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp82) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (divok (Nat.le_trans (Nat.sub_le x.free (floorBytes x)) h.free) h.price nz)) (writePlaceDestV2_immediate_ok (chk ((x.free - (floorBytes x)) / x.price) (Nat.le_trans (Nat.div_le_self (x.free - (floorBytes x)) x.price) (Nat.le_trans (Nat.sub_le x.free (floorBytes x)) h.free))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (minok (entryMemoryWithCaller cm) h.layers (Nat.le_trans (Nat.div_le_self (x.free - (floorBytes x)) x.price) (Nat.le_trans (Nat.sub_le x.free (floorBytes x)) h.free))) (writePlaceV2_immediate_ok (chk (min x.layers ((x.free - (floorBytes x)) / x.price)) (Nat.le_trans (Nat.min_le_left x.layers ((x.free - (floorBytes x)) / x.price)) h.layers)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem spillTest (x : Input) (cm : CallerMemory) (h : Bounds x)  :
    RunsToV2 program (at46 x cm) (at48 x cm) := by
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (count x) (Nat.le_trans (layer_le x) h.layers)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.layers h.layers) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (count x) (Nat.le_trans (layer_le x) h.layers)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (subok h.layers (Nat.le_trans (layer_le x) h.layers) (layer_le x))) (writePlaceDestV2_immediate_ok (chk (x.layers - (count x)) (Nat.le_trans (Nat.sub_le x.layers (count x)) h.layers)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (bool_ok (host x)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (castHost (host x) rfl) (writePlaceDestV2_immediate_ok (chk (if host x then 1 else 0) (by split <;> decide)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (floorBytes x) (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (count x) (Nat.le_trans (layer_le x) h.layers)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.price h.price) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (mulok (entryMemoryWithCaller cm) (Nat.le_trans (layer_le x) h.layers) h.price) (writePlaceV2_immediate_ok (chk (Spec.sat ((count x) * x.price)) (cap_ok ((count x) * x.price))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (both_ok (cap_ok _) (cap_ok ((count x) * x.price))) rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (sat_trace 0 (some ⟨90,[]⟩) (some 48) [_] cm (entryMemoryWithCaller cm) (cap_ok _) (cap_ok ((count x) * x.price))) <|
    RunsToV2.step (s' := (stateV2 (frameV2 0 48 0 [em,slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,slot (rate x),dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,slot (units x),dd,dd,dd,dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,bs (host x),dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,dd,dd,dd,em,dd,dd,slot (count x),dd,dd,dd,dd,dd,dd,dd,dd,em,slot (count x),slot (x.layers - (count x)),dd,dd,slot (if host x then 1 else 0),dd,slot x.mode,slot (Spec.sat ((floorBytes x) + (Spec.sat ((count x) * x.price)))),em,em,dd,dd]) cm (entryMemoryWithCaller cm))) (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk (Spec.sat ((floorBytes x) + (Spec.sat ((count x) * x.price)))) (cap_ok ((floorBytes x) + (Spec.sat ((count x) * x.price))))) rfl rfl)) <|
    .refl _

theorem retTest (x : Input) (cm : CallerMemory) (h : Bounds x)  :
    RunsToV2 program (at48 x cm) (stateV2 (frameV2 0 51 0 [.immediate (some (.adtVal 0 (.tuple [.scalar (word (count x)),.scalar (word (x.layers - count x)),.scalar (word (if host x then 1 else 0)),.scalar (word x.mode),.scalar (word (Spec.sat (floorBytes x + Spec.sat (count x * x.price))))]))),slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)) := by
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (adt0 rfl (Nat.le_trans (layer_le x) h.layers) (Nat.le_trans (Nat.sub_le x.layers (count x)) h.layers) (show (if host x then 1 else 0) ≤ limit by split <;> decide) h.mode (cap_ok (floorBytes x + Spec.sat (count x * x.price)))) (writePlaceDestV2_immediate_ok (valid0 (Nat.le_trans (layer_le x) h.layers) (Nat.le_trans (Nat.sub_le x.layers (count x)) h.layers) (show (if host x then 1 else 0) ≤ limit by split <;> decide) h.mode (cap_ok (floorBytes x + Spec.sat (count x * x.price)))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _


end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
theorem mode0 (x : Input) (cm : CallerMemory) (h : Bounds x)  (hm : x.mode = 0) :
    RunsToV2 program (at0 x cm) (at5 x cm) := by
  have branch : evalSwitchBranches .isize (word x.mode).bits 1 [(0#128,4),(1#128,3),(2#128,2)] = .ok 4 := by
    rw [hm]; rfl
  unfold at5; rw [show rate x = x.fp by simp [rate,hm]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_switchInt_scalar (target := 4) rfl rfl rfl rfl rfl rfl branch) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.fp h.fp) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem mode1 (x : Input) (cm : CallerMemory) (h : Bounds x)  (hm : x.mode = 1) :
    RunsToV2 program (at0 x cm) (at5 x cm) := by
  have branch : evalSwitchBranches .isize (word x.mode).bits 1 [(0#128,4),(1#128,3),(2#128,2)] = .ok 3 := by
    rw [hm]; rfl
  unfold at5; rw [show rate x = x.int8 by simp [rate,hm]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_switchInt_scalar (target := 3) rfl rfl rfl rfl rfl rfl branch) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.int8 h.int8) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem mode2 (x : Input) (cm : CallerMemory) (h : Bounds x)  (hm : x.mode = 2) :
    RunsToV2 program (at0 x cm) (at5 x cm) := by
  have branch : evalSwitchBranches .isize (word x.mode).bits 1 [(0#128,4),(1#128,3),(2#128,2)] = .ok 2 := by
    rw [hm]; rfl
  unfold at5; rw [show rate x = x.nv by simp [rate,hm]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_switchInt_scalar (target := 2) rfl rfl rfl rfl rfl rfl branch) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.nv h.nv) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem mode3 (x : Input) (cm : CallerMemory) (h : Bounds x) (h0 : x.mode ≠ 0) (h1 : x.mode ≠ 1) (h2 : x.mode ≠ 2) :
    RunsToV2 program (at0 x cm) (at5 x cm) := by
  have branch : evalSwitchBranches .isize (word x.mode).bits 1 [(0#128,4),(1#128,3),(2#128,2)] = .ok 1 := by
    exact othermode h.mode (by omega)
  unfold at5; rw [show rate x = x.basin by simp [rate,h0, h1, h2]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_switchInt_scalar (target := 1) rfl rfl rfl rfl rfl rfl branch) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.basin h.basin) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem tiertrue (x : Input) (cm : CallerMemory) (h : Bounds x) (c33 : host x = true) :
    RunsToV2 program (at33 x cm) (at36 x cm) := by
  unfold at36; rw [ite_eq_left c33]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (base x) (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (bool_ok (host x)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_bool (target := 34) rfl rfl rfl rfl rfl rfl (by rw [c33]; rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.proxy h.proxy) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem tierfalse (x : Input) (cm : CallerMemory) (h : Bounds x) (c33 : host x = false) :
    RunsToV2 program (at33 x cm) (at36 x cm) := by
  unfold at36; rw [ite_eq_right (show ¬host x = true by simp [c33])]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (base x) (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (bool_ok (host x)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_bool (target := 35) rfl rfl rfl rfl rfl rfl (by rw [c33]; rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.head h.head) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem takeFull (x : Input) (cm : CallerMemory) (h : Bounds x) (c27 : decide (full x ≤ x.free) = true) :
    RunsToV2 program (at27 x cm) (stateV2 (frameV2 0 51 0 [.immediate (some (.adtVal 0 (.tuple [.scalar (word x.layers),.scalar (word 0),.scalar (word 0),.scalar (word x.mode),.scalar (word (full x))]))),slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)) := by
  exact
    RunsToV2.step (evalStepV2_switchInt_bool (target := 28) rfl rfl rfl rfl rfl rfl (by rw [c27]; rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.layers h.layers) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (full x) (cap_ok _)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (adt0 rfl h.layers (show 0 ≤ limit by decide) (show 0 ≤ limit by decide) h.mode (cap_ok _)) (writePlaceDestV2_immediate_ok (valid0 h.layers (show 0 ≤ limit by decide) (show 0 ≤ limit by decide) h.mode (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem fallback (x : Input) (cm : CallerMemory) (_h : Bounds x) (c27 : decide (full x ≤ x.free) = false) :
    RunsToV2 program (at27 x cm) (at29 x cm) := by
  exact
    RunsToV2.step (evalStepV2_switchInt_bool (target := 29) rfl rfl rfl rfl rfl rfl (by rw [c27]; rfl)) <|
    .refl _

theorem rejectPlan (x : Input) (cm : CallerMemory) (h : Bounds x) (c38 : decide (x.free < floorBytes x) = true) :
    RunsToV2 program (at38 x cm) (stateV2 (frameV2 0 51 0 [.immediate (some (.adtVal 1 (.tuple [.scalar (word (floorBytes x)),.scalar (word x.free)]))),slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)) := by
  exact
    RunsToV2.step (evalStepV2_switchInt_bool (target := 39) rfl rfl rfl rfl rfl rfl (by rw [c38]; rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (floorBytes x) (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.free h.free) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (adt1 rfl (cap_ok _) h.free) (writePlaceDestV2_immediate_ok (valid1 (cap_ok _) h.free) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem fitPlan (x : Input) (cm : CallerMemory) (_h : Bounds x) (c38 : decide (x.free < floorBytes x) = false) :
    RunsToV2 program (at38 x cm) (at40 x cm) := by
  exact
    RunsToV2.step (evalStepV2_switchInt_bool (target := 40) rfl rfl rfl rfl rfl rfl (by rw [c38]; rfl)) <|
    .refl _


end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
theorem supported0True (x : Input) (cm : CallerMemory) (h : Bounds x) (hr : rate x ≠ 0) (hm : x.mode = 3) :
    RunsToV2 program (at5 x cm) (at19 x cm) := by
  have cmp19 := (eqok (rate_le h) (show 0 ≤ limit by decide))
  rw [decide_eq_false hr] at cmp19
  have cmp30 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_true hm] at cmp30
  unfold at19; rw [show units x = x.seq by simp [units,hm]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (rate x) (rate_le h)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp19) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp30) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.seq h.seq) rfl rfl)) <|
    RunsToV2.step rfl <|
    .refl _

theorem supported0False (x : Input) (cm : CallerMemory) (h : Bounds x) (hr : rate x ≠ 0) (hm : x.mode ≠ 3) :
    RunsToV2 program (at5 x cm) (at19 x cm) := by
  have cmp19 := (eqok (rate_le h) (show 0 ≤ limit by decide))
  rw [decide_eq_false hr] at cmp19
  have cmp30 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_false hm] at cmp30
  unfold at19; rw [show units x = Spec.sat (x.ctx * x.seq) by simp [units,hm]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (rate x) (rate_le h)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp19) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp30) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.ctx h.ctx) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.seq h.seq) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (mulok (entryMemoryWithCaller cm) h.ctx h.seq) (writePlaceV2_immediate_ok (chk (Spec.sat (x.ctx * x.seq)) (cap_ok (x.ctx * x.seq))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem unsupported1 (x : Input) (cm : CallerMemory) (h : Bounds x) (hr : rate x = 0) (hm : x.mode = 3) :
    RunsToV2 program (at5 x cm) (stateV2 (frameV2 0 51 0 [.immediate (some (.adtVal 2 (.tuple [.scalar (word x.mode)]))),slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)) := by
  have cmp19 := (eqok (rate_le h) (show 0 ≤ limit by decide))
  rw [decide_eq_true hr] at cmp19
  have cmp21 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_true hm] at cmp21
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (rate x) (rate_le h)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp19) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp21) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (adt2 rfl h.mode) (writePlaceDestV2_immediate_ok (valid2 h.mode) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem supported2False (x : Input) (cm : CallerMemory) (h : Bounds x) (hr : rate x = 0) (hm : x.mode ≠ 3) (hc : ¬x.ctx ≠ 0) :
    RunsToV2 program (at5 x cm) (at19 x cm) := by
  have cmp19 := (eqok (rate_le h) (show 0 ≤ limit by decide))
  rw [decide_eq_true hr] at cmp19
  have cmp21 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_false hm] at cmp21
  have cmp23 := (neok h.ctx (show 0 ≤ limit by decide))
  rw [decide_eq_false hc] at cmp23
  have cmp30 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_false hm] at cmp30
  unfold at19; rw [show units x = Spec.sat (x.ctx * x.seq) by simp [units,hm]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (rate x) (rate_le h)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp19) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp21) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.ctx h.ctx) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp23) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp30) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.ctx h.ctx) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.seq h.seq) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (mulok (entryMemoryWithCaller cm) h.ctx h.seq) (writePlaceV2_immediate_ok (chk (Spec.sat (x.ctx * x.seq)) (cap_ok (x.ctx * x.seq))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem supported3False (x : Input) (cm : CallerMemory) (h : Bounds x) (hr : rate x = 0) (hm : x.mode ≠ 3) (hc : x.ctx ≠ 0) (hs : ¬x.seq ≠ 0) :
    RunsToV2 program (at5 x cm) (at19 x cm) := by
  have cmp19 := (eqok (rate_le h) (show 0 ≤ limit by decide))
  rw [decide_eq_true hr] at cmp19
  have cmp21 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_false hm] at cmp21
  have cmp23 := (neok h.ctx (show 0 ≤ limit by decide))
  rw [decide_eq_true hc] at cmp23
  have cmp25 := (neok h.seq (show 0 ≤ limit by decide))
  rw [decide_eq_false hs] at cmp25
  have cmp30 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_false hm] at cmp30
  unfold at19; rw [show units x = Spec.sat (x.ctx * x.seq) by simp [units,hm]]
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (rate x) (rate_le h)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp19) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp21) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.ctx h.ctx) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp23) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.seq h.seq) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp25) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp30) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.ctx h.ctx) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.seq h.seq) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (mulok (entryMemoryWithCaller cm) h.ctx h.seq) (writePlaceV2_immediate_ok (chk (Spec.sat (x.ctx * x.seq)) (cap_ok (x.ctx * x.seq))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _

theorem unsupported4 (x : Input) (cm : CallerMemory) (h : Bounds x) (hr : rate x = 0) (hm : x.mode ≠ 3) (hc : x.ctx ≠ 0) (hs : x.seq ≠ 0) :
    RunsToV2 program (at5 x cm) (stateV2 (frameV2 0 51 0 [.immediate (some (.adtVal 2 (.tuple [.scalar (word x.mode)]))),slot x.free,slot x.fixed,slot x.layers,slot x.price,slot x.head,slot x.proxy,slot x.fp,slot x.int8,slot x.nv,slot x.basin,slot x.scratch,slot x.reserve,bs x.flist,slot x.ctx,slot x.seq,slot x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)) := by
  have cmp19 := (eqok (rate_le h) (show 0 ≤ limit by decide))
  rw [decide_eq_true hr] at cmp19
  have cmp21 := (eqok h.mode (show 3 ≤ limit by decide))
  rw [decide_eq_false hm] at cmp21
  have cmp23 := (neok h.ctx (show 0 ≤ limit by decide))
  rw [decide_eq_true hc] at cmp23
  have cmp25 := (neok h.seq (show 0 ≤ limit by decide))
  rw [decide_eq_true hs] at cmp25
  exact
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk (rate x) (rate_le h)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp19) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp21) (writePlaceDestV2_immediate_ok (bool_ok false) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.ctx h.ctx) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp23) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.seq h.seq) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cmp25) (writePlaceDestV2_immediate_ok (bool_ok true) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk x.mode h.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local rfl rfl rfl rfl (adt2 rfl h.mode) (writePlaceDestV2_immediate_ok (valid2 h.mode) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    .refl _


end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

theorem whole (x : Input) (cm : CallerMemory) (hcm : validCallerMemory cm = true) (h : Bounds x) :
    RunsV2 program (fun o => o = .returned ⟨solve x,cm⟩) (at0 x cm) := by
  have enter : RunsToV2 program (at0 x cm) (at5 x cm) := by
    by_cases a : x.mode = 0
    · exact mode0 x cm h a
    by_cases b : x.mode = 1
    · exact mode1 x cm h b
    by_cases c : x.mode = 2
    · exact mode2 x cm h c
    exact mode3 x cm h a b c
  refine runsToV2_runsV2 enter ?_
  unfold solve
  split
  · rename_i hu
    rcases hu with ⟨hr,hu⟩
    by_cases hm : x.mode = 3
    · exact runsToV2_runsV2 (unsupported1 x cm h hr hm)
        (runsV2_done (evalStepV2_return_entry_ok hcm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl)
    have hp := hu.resolve_left hm
    exact runsToV2_runsV2 (unsupported4 x cm h hr hm hp.1 hp.2)
      (runsV2_done (evalStepV2_return_entry_ok hcm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl)
  rename_i hu
  have ok : RunsToV2 program (at5 x cm) (at19 x cm) := by
    by_cases hr : rate x = 0
    · have hm : x.mode ≠ 3 := fun e => hu ⟨hr,.inl e⟩
      by_cases hc : x.ctx ≠ 0
      · exact supported3False x cm h hr hm hc (fun hn => hu ⟨hr,.inr ⟨hc,hn⟩⟩)
      exact supported2False x cm h hr hm hc
    by_cases hm : x.mode = 3
    · exact supported0True x cm h hr hm
    exact supported0False x cm h hr hm
  refine runsToV2_runsV2 ok (runsToV2_runsV2 (middle x cm h) ?_)
  split
  · rename_i enough
    exact runsToV2_runsV2 (takeFull x cm h (decide_eq_true enough))
      (runsV2_done (evalStepV2_return_entry_ok hcm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl)
  rename_i low
  refine runsToV2_runsV2 (fallback x cm h (decide_eq_false low)) ?_
  have select : RunsToV2 program (at29 x cm) (at33 x cm) := by
    cases c : x.flist
    · exact hostAlt x cm h c
    · exact hostTest x cm h c
  have tier : RunsToV2 program (at33 x cm) (at36 x cm) := by
    cases c : host x
    · exact tierfalse x cm h c
    · exact tiertrue x cm h c
  refine runsToV2_runsV2 select (runsToV2_runsV2 tier (runsToV2_runsV2 (floorTest x cm h) ?_))
  split
  · rename_i no
    exact runsToV2_runsV2 (rejectPlan x cm h (decide_eq_true no))
      (runsV2_done (evalStepV2_return_entry_ok hcm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl)
  rename_i yes
  have layers : RunsToV2 program (at40 x cm) (at46 x cm) := by
    by_cases z : x.price = 0
    · exact zeroTest x cm h z
    exact divTest x cm h z
  refine runsToV2_runsV2 (fitPlan x cm h (decide_eq_false yes)) (runsToV2_runsV2 layers ?_)
  exact runsToV2_runsV2 (spillTest x cm h) (runsToV2_runsV2 (retTest x cm h)
    (runsV2_done (evalStepV2_return_entry_ok hcm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

end Proof

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Spec
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

theorem correct (q : Query) (hv : ValidEntryArgsV2 body_0 q) :
    WellFormedV2 (entryProgForBody program 0) q ∧ Spec.goal program q := by
  let ctx : BodyCtx := ⟨program,0,body_0⟩
  have hi := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc : checkArgsMatchV2 q.args [ty,ty,ty,ty,ty,ty,ty,ty,ty,ty,ty,ty,.bool,ty,ty,ty] = true := hv.2.1
  obtain ⟨_,_,e0,h0,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a0,rfl,ha0⟩ := unpack h0
  obtain ⟨_,_,e1,h1,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a1,rfl,ha1⟩ := unpack h1
  obtain ⟨_,_,e2,h2,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a2,rfl,ha2⟩ := unpack h2
  obtain ⟨_,_,e3,h3,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a3,rfl,ha3⟩ := unpack h3
  obtain ⟨_,_,e4,h4,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a4,rfl,ha4⟩ := unpack h4
  obtain ⟨_,_,e5,h5,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a5,rfl,ha5⟩ := unpack h5
  obtain ⟨_,_,e6,h6,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a6,rfl,ha6⟩ := unpack h6
  obtain ⟨_,_,e7,h7,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a7,rfl,ha7⟩ := unpack h7
  obtain ⟨_,_,e8,h8,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a8,rfl,ha8⟩ := unpack h8
  obtain ⟨_,_,e9,h9,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a9,rfl,ha9⟩ := unpack h9
  obtain ⟨_,_,e10,h10,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a10,rfl,ha10⟩ := unpack h10
  obtain ⟨_,_,e11,h11,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a11,rfl,ha11⟩ := unpack h11
  obtain ⟨_,_,e12,h12,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a12,rfl⟩ := checkValV2_bool_iff.mp h12
  obtain ⟨_,_,e13,h13,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a13,rfl,ha13⟩ := unpack h13
  obtain ⟨_,_,e14,h14,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a14,rfl,ha14⟩ := unpack h14
  obtain ⟨_,_,e15,h15,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨a15,rfl,ha15⟩ := unpack h15
  unfold Spec.goal
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,checkArgsMatchV2_nil_iff.mp hc] at hi ⊢
  let x : Input := ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15⟩
  have h : Bounds x := ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10,ha11,ha13,ha14,ha15⟩
  simp only [vbits a0 ha0,vbits a1 ha1,vbits a2 ha2,vbits a3 ha3,vbits a4 ha4,vbits a5 ha5,vbits a6 ha6,vbits a7 ha7,vbits a8 ha8,vbits a9 ha9,vbits a10 ha10,vbits a11 ha11,vbits a13 ha13,vbits a14 ha14,vbits a15 ha15]
  exact wellFormed_and_behaviorV2_of_runsV2 hi (whole x q.callerMem hv.1 h)

theorem verify : Expected.claim := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,by decide,?_,body_0,rfl,fun q hv => (correct q hv).2⟩
  intro i body h
  cases i with
  | zero => injection h with e; subst e; exact ⟨rfl,by decide,fun q hv _ => (correct q hv).1⟩
  | succ i =>
    cases i with
    | zero => injection h with e; subst e; exact ⟨rfl,by decide,fun q hv _ => entry1 q hv⟩
    | succ i =>
      cases i with
      | zero => injection h with e; subst e; exact ⟨rfl,by decide,fun q hv _ => entry2 q hv⟩
      | succ i =>
        cases i with
        | zero => injection h with e; subst e; exact ⟨rfl,by decide,fun q hv _ => entry3 q hv⟩
        | succ i =>
          cases i with
          | zero => injection h with e; subst e; exact ⟨rfl,by decide,fun q hv _ => entry4 q hv⟩
          | succ i =>
            cases h
end Proof
