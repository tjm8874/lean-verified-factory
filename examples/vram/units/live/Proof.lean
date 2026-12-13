prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Int.Lemmas
import Init.Omega
import Expected
import Anneal.MirWp.Scalars
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.ProofErgonomics
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.SoundnessHelpers
import Trusted.MirSemantics.CoreContracts
open Trusted.MirAst Trusted.MirSemantics

/- Machine words and the checked division contract. A borrowed Option payload gets a stack allocation. -/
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
def quotient (a b : Nat) : Val :=
  .optionVal (if b = 0 then none else some (.scalar ⟨.isize, false, BitVec.ofNat 128 (a / b)⟩))
def layers (n p a : Nat) := if p = 0 then n else min n (a / p)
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

theorem normalized {a : Nat} (ha : a ≤ limit) :
    (truncateBits .isize (BitVec.ofNat 128 a)).toNat = a := by
  unfold limit at ha
  rw [trunc _ (by omega), Nat.mod_eq_of_lt (by omega : a < 2^64)]
  exact vbits a ha

theorem checked (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    execCoreCallWithMemOutcome m .usizeCheckedDiv
      [(ty,.scalar (word a)), (ty,.scalar (word b))] (.option ty) =
      .ok (Proof.quotient a b) m := by
  change CoreCallOutcome.ofExcept (if Nat.beq (truncateBits .isize (BitVec.ofNat 128 b)).toNat 0
    then Except.ok (.optionVal none, m)
    else Except.ok (.optionVal (some (.scalar (word
      ((truncateBits .isize (BitVec.ofNat 128 a)).toNat /
       (truncateBits .isize (BitVec.ofNat 128 b)).toNat)))), m)) = _
  rw [normalized ha, normalized hb]
  cases b <;> rfl

theorem quotient_ok {a : Nat} (b : Nat) (ha : a ≤ limit) :
    checkValV2 (Proof.quotient a b) (.option ty) = true := by
  cases b with
  | zero => rfl
  | succ b => exact chk _ (Nat.le_trans (Nat.div_le_self a _) ha)

open Anneal.MirWp.LeBytesBridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
noncomputable abbrev nid (cm : CallerMemory) := (entryMemoryWithCaller cm).nextAllocId
noncomputable def bytes (v : Nat) :=
  (encodeUInt profileV2TargetEndian 8 v).map (fun b => AllocByte.init b none)
noncomputable abbrev pack (v : Nat) := bytes 1 ++ bytes v
noncomputable def alloc (cm : CallerMemory) (bs : List AllocByte) : Allocation :=
  ⟨nid cm,3,.mut,bs,true⟩
noncomputable def mem (cm : CallerMemory) (bs : List AllocByte) : MemoryState :=
  {entryMemoryWithCaller cm with nextAllocId := nid cm + 1, allocations := cm.allocations ++ [alloc cm bs]}
theorem find (cm : CallerMemory) (bs : List AllocByte) :
    findAllocation (nid cm) (cm.allocations ++ [alloc cm bs]) = some (alloc cm bs) := by
  refine (findAllocation_append_entry_nid (cm:=cm) (ext:=[alloc cm bs]) 0).trans ?_
  change (if Nat.beq (nid cm) (nid cm) then some (alloc cm bs) else none) = _
  simp

theorem raw (a : Nat) : initBytes? (bytes a) = some (encodeUInt profileV2TargetEndian 8 a) := by rfl

theorem unpacked (a : Nat) (ha : a ≤ limit) :
    decodeValV2 profileV2TargetEndian ty (bytes a) = .ok (some (.scalar (word a))) := by
  change decodeVal profileV2TargetEndian ty (bytes a) = _
  unfold decodeVal
  dsimp only
  rw [raw]; dsimp only; rw [decodeUInt_encodeUInt]
  unfold limit at ha
  rw [show Nat.mod a (Nat.pow 2 (8*8)) = a from Nat.mod_eq_of_lt (by change a < 2^64; omega)]
  have he : truncateBits .isize (BitVec.ofNat 128 a) = BitVec.ofNat 128 a := by
    rw [trunc _ (by omega),Nat.mod_eq_of_lt (show a < 2^64 by omega)]
  have hv : evalConstLit ty (.scalar (BitVec.ofNat 128 a)) = .ok (.scalar (word a)) := by
    dsimp only [ty,evalConstLit]; rw [he]; simp [word]
  rw [hv]
  rfl

theorem packed (a : Nat) (ha : a ≤ limit) :
    encodeValV2 profileV2TargetEndian (.option ty) (.optionVal (some (.scalar (word a)))) =
      .ok (pack a) := by
  have hv : checkVal (.scalar (word a)) ty = true := chk a ha
  have enc : encodeValV2 profileV2TargetEndian ty (.scalar (word a)) = .ok (bytes a) := by
    unfold encodeValV2
    rw [chk a ha]
    change encodeVal profileV2TargetEndian ty (.scalar (word a)) = _
    unfold encodeVal
    rw [hv]
    simp only [vbits a ha]
    rfl
  have ok : checkValV2 (.optionVal (some (.scalar (word a)))) (.option ty) = true := chk a ha
  unfold encodeValV2
  rw [ok]
  dsimp only
  rw [enc]
  rfl

theorem stored (cm : CallerMemory) (a : Nat) (ha : a ≤ limit) :
    storeIndirectV2 (allocateStack (entryMemoryWithCaller cm) ⟨16,3⟩).1 (.option ty) ⟨nid cm,0⟩
      (.optionVal (some (.scalar (word a)))) = .ok (mem cm (pack a)) := by
  have h := packed a ha
  unfold storeIndirectV2
  rw [h]
  let init := List.replicate 16 AllocByte.uninit
  change writeBytes (mem cm init) ⟨nid cm,0⟩ 3 (pack a) = _
  unfold writeBytes
  dsimp only [mem]
  rw [find]
  change Except.ok ({mem cm init with allocations := replaceAllocation (alloc cm (pack a)) (cm.allocations ++ [alloc cm init])}) = _
  rw [replaceAllocation_append_entry_nid (cm:=cm) (k:=0) (a':=alloc cm (pack a)) rfl]
  have he : replaceAllocation (alloc cm (pack a)) [alloc cm init] = [alloc cm (pack a)] := by
    simp [replaceAllocation,alloc]
  rw [he]
  rfl

noncomputable abbrev start (cm : CallerMemory) := MemPlace.mk (nid cm) 0
noncomputable abbrev field (cm : CallerMemory) := MemPlace.mk (nid cm) 8
noncomputable abbrev addr (cm : CallerMemory) := PtrVal.mk (some (nid cm)) 8 .isize
abbrev payload : List ProjectionElem := [.downcast 1,.field 0 ty]
theorem read0 (cm : CallerMemory) (a : Nat) :
    readBytes (mem cm (pack a)) (start cm) 16 3 = .ok (pack a) := by
  unfold readBytes; dsimp only [mem,start]; rw [find]; rfl
theorem read8 (cm : CallerMemory) (a : Nat) :
    readBytes (mem cm (pack a)) (field cm) 8 3 = .ok (bytes a) := by
  refine (readBytes_ok_of_alloc (m:=mem cm (pack a)) (place:=field cm) (size:=8) (alignLog2:=3) (a := alloc cm (pack a)) (find cm (pack a)) rfl rfl (by change (Nat.ble 3 3 && Nat.beq (Nat.mod 8 (Nat.pow 2 3)) 0) = true; decide)).trans ?_
  change Except.ok (((pack a).drop 8).take 8) = _
  rw [show (pack a).drop 8 = bytes a by rfl, List.take_of_length_le (by exact Nat.le_refl 8)]
theorem unpackedOpt (a : Nat) (ha : a ≤ limit) :
    decodeValV2 profileV2TargetEndian (.option ty) (pack a) =
      .ok (some (.optionVal (some (.scalar (word a))))) := by
  unfold decodeValV2
  dsimp only
  have hd : (pack a).drop (Nat.pow 2 3) = bytes a := by rfl
  rw [show layoutOfTyV2 ty = some ⟨8,3⟩ by rfl]
  dsimp only
  rw [hd,unpacked a ha]
  rfl
theorem load0 (cm : CallerMemory) (a : Nat) (ha : a ≤ limit) :
    loadIndirectV2 (mem cm (pack a)) (.option ty) (start cm) =
      .ok (some (.optionVal (some (.scalar (word a))))) := by
  unfold loadIndirectV2
  rw [show layoutOfTyV2 (.option ty) = some ⟨16,3⟩ by rfl]
  dsimp only
  rw [read0]; exact unpackedOpt a ha
theorem load8 (cm : CallerMemory) (a : Nat) (ha : a ≤ limit) :
    loadIndirectV2 (mem cm (pack a)) ty (field cm) = .ok (some (.scalar (word a))) := by
  unfold loadIndirectV2
  rw [show layoutOfTyV2 ty = some ⟨8,3⟩ by rfl]
  dsimp only
  rw [read8]; exact unpacked a ha

theorem project (cm : CallerMemory) (a : Nat) (ha : a ≤ limit) :
    projectMemoryPlaceV2 (mem cm (pack a)) (nid cm) 0 (.option ty) [] payload =
      .ok (ty,8) := by
  have hl : loadOptAlignV2 (mem cm (pack a)) (.option ty) ⟨nid cm,0⟩
      (downcastAlignAtV2 none (.option ty) []) =
        .ok (some (.optionVal (some (.scalar (word a))))) := load0 cm a ha
  unfold projectMemoryPlaceV2 payload
  rw [projectMemoryPlaceAuxV2]
  rw [show projectMemoryLayoutV2 (.option ty) [] = .ok (.option ty,0) by rfl]
  dsimp only
  rw [hl]
  rfl

theorem pointer (cm : CallerMemory) (a : Nat) (ha : a ≤ limit) :
    refValidInMem (mem cm (pack a)) .shared ty (.ptr (addr cm)) = .ok () := by
  unfold refValidInMem
  dsimp only [mem,addr]
  rw [find, show layoutOfTyV2 ty = some ⟨8,3⟩ by rfl]
  dsimp only
  have hd : ((alloc cm (pack a)).bytes.drop (8:UInt64).toNat).take 8 = bytes a := by rfl
  rw [hd, unpacked a ha]
  rw [show isAligned (alloc cm (pack a)) (8:UInt64).toNat 3 = true by
    change (Nat.ble 3 3 && Nat.beq (Nat.mod 8 (Nat.pow 2 3)) 0) = true; decide]
  rfl

theorem promote {ts : List MirTy} {ls ls' : List LocalSlot} {i : Nat} (cm : CallerMemory)
    {a : Nat} (ha : a ≤ limit)
    (ht : Trusted.MirSemantics.getElem? ts i = some (.option ty))
    (hl : Trusted.MirSemantics.getElem? ls i =
      some (.immediate (some (.optionVal (some (.scalar (word a)))))))
    (hw : setElem? ls i (.indirect (start cm)) = some ls') :
    promoteLocalToMemory ts ls (entryMemoryWithCaller cm) i =
      .ok (.option ty,start cm,ls',mem cm (pack a)) := by
  unfold promoteLocalToMemory
  rw [ht,hl]
  dsimp only
  rw [show layoutOfTyV2 (.option ty) = some ⟨16,3⟩ by rfl]
  dsimp only
  have h := stored cm a ha
  rw [show (allocateStack (entryMemoryWithCaller cm) ⟨16,3⟩).2 = start cm by rfl]
  unfold start at *
  rw [h]; dsimp only;rw [hw]

theorem borrow {ts : List MirTy} {ls ls' : List LocalSlot} {i : Nat} (cm : CallerMemory)
    {a : Nat} (ha : a ≤ limit)
    (ht : Trusted.MirSemantics.getElem? ts i = some (.option ty))
    (hl : Trusted.MirSemantics.getElem? ls i =
      some (.immediate (some (.optionVal (some (.scalar (word a)))))))
    (hw : setElem? ls i (.indirect (start cm)) = some ls') :
    evalRvalueV2 ts ls (entryMemoryWithCaller cm) (.ref .shared ty)
      (.ref .shared ⟨i,payload⟩) [] = .ok (.ptr (addr cm),ls',mem cm (pack a)) := by
  have h : placeAddrV2 ts ls (entryMemoryWithCaller cm) true i payload =
      .ok (ty,.mut,addr cm,ls',mem cm (pack a)) := by
    unfold payload
    rw [placeAddrV2]
    rw [promote cm ha ht hl hw]
    dsimp only [start]
    rw [project cm a ha]
    rfl
    intro _ e; cases e
  change evalRefRvalueV2 ts ls (entryMemoryWithCaller cm) (.ref .shared ty)
    .shared ⟨i,payload⟩ [] = _
  unfold evalRefRvalueV2
  dsimp only
  rw [show resolveIndexProjsV2 ts ls (entryMemoryWithCaller cm) payload = .ok payload by rfl]
  dsimp only
  rw [ht,h]
  dsimp only
  rw [pointer cm a ha]
  rfl

theorem deref {ts : List MirTy} {ls : List LocalSlot} {i : Nat} (cm : CallerMemory)
    {a : Nat} (ha : a ≤ limit)
    (ht : Trusted.MirSemantics.getElem? ts i = some (.ref .shared ty))
    (hl : Trusted.MirSemantics.getElem? ls i = some (.immediate (some (.ptr (addr cm))))) :
    evalRvalueV2 ts ls (mem cm (pack a)) ty
      (.use (.copy ⟨i,[.deref]⟩)) [] = .ok (.scalar (word a),ls,mem cm (pack a)) := by
  have hr : readPlaceV2 ts ls (mem cm (pack a)) false ⟨i,[.deref]⟩ =
      .ok (ty,some (.scalar (word a)),ls,mem cm (pack a)) := by
    unfold readPlaceV2
    dsimp only
    rw [ht,hl]
    dsimp only [addr]
    have hd : loadIndirectV2 (mem cm (pack a)) ty ⟨nid cm,(8:UInt64).toNat⟩ =
        .ok (some (.scalar (word a))) := load8 cm a ha
    rw [hd]
    rfl
  dsimp only [evalRvalueV2,evalOperandToSlotV2]
  rw [hr]
  rfl

theorem again {ts : List MirTy} {ls : List LocalSlot} {i : Nat} (cm : CallerMemory)
    {a : Nat} (ha : a ≤ limit)
    (ht : Trusted.MirSemantics.getElem? ts i = some (.option ty))
    (hl : Trusted.MirSemantics.getElem? ls i = some (.indirect (start cm))) :
    evalRvalueV2 ts ls (mem cm (pack a)) ty
      (.use (.copy ⟨i,payload⟩)) [] = .ok (.scalar (word a),ls,mem cm (pack a)) := by
  have hr : readPlaceV2 ts ls (mem cm (pack a)) false ⟨i,payload⟩ =
      .ok (ty,some (.scalar (word a)),ls,mem cm (pack a)) := by
    unfold readPlaceV2
    dsimp only
    rw [ht,hl]
    dsimp only [start]
    rw [show resolveIndexProjsV2 ts ls (mem cm (pack a)) payload = .ok payload by rfl]
    dsimp only
    rw [project cm a ha]
    dsimp only
    have hd : loadPlaceLeafAtV2 (mem cm (pack a)) (.option ty) payload ty ⟨nid cm,8⟩ =
        .ok (some (.scalar (word a))) := load8 cm a ha
    rw [hd]
    rfl
  dsimp only [evalRvalueV2,evalOperandToSlotV2]
  rw [hr]
  rfl

noncomputable def deadAlloc (cm : CallerMemory) (a : Nat) :=
  {alloc cm (pack a) with live := false}
noncomputable def gone (cm : CallerMemory) (a : Nat) :=
  {mem cm (pack a) with allocations := cm.allocations ++ [deadAlloc cm a]}

theorem free (cm : CallerMemory) (a : Nat) :
    deallocateLocal (mem cm (pack a)) (.indirect (start cm)) = .ok (gone cm a) := by
  unfold deallocateLocal deallocateStack
  dsimp only [mem,start]
  rw [find]
  change Except.ok ({mem cm (pack a) with allocations := replaceAllocation (deadAlloc cm a) (cm.allocations ++ [alloc cm (pack a)])}) = _
  rw [replaceAllocation_append_entry_nid (cm:=cm) (k:=0) (a':=deadAlloc cm a) rfl]
  have he : replaceAllocation (deadAlloc cm a) [alloc cm (pack a)] = [deadAlloc cm a] := by
    simp [replaceAllocation,deadAlloc,alloc]
  rw [he]
  rfl

theorem restore {cm : CallerMemory} (hv : validCallerMemory cm = true) (a : Nat)
    (ls : List LocalSlot) : extractReturnMemoryV2 cm (gone cm a) ls = cm := by
  rw [extractReturnMemoryV2_of_sub_or_dead ls]
  · exact extractCallerMemory_append _ hv
  intro v h
  change v ∈ cm.allocations ++ [deadAlloc cm a] at h
  rcases List.mem_append.mp h with l|r
  · exact .inl (mem_allocIdsOf l)
  · have e : v = deadAlloc cm a := List.mem_singleton.mp r
    rw [e]
    exact .inr rfl

end Proof

/- The original layer helper, both at entry and under the solver call in block 18. -/
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
-- A helper is checked both at its own entry and in the original call stack.
noncomputable abbrev forLayer : Option FrameState → Program
  | none => entryProgForBody program 5
  | some _ => program

abbrev pushed (caller : Option FrameState) (b i : Nat) (ls : List LocalSlot) (cm : CallerMemory) (m : MemoryState) :=
  match caller with
  | none => stateV2 (frameV2 5 b i ls) cm m
  | some c => stackStateV2 [callFrameV2 5 b i ls (some ⟨58,[]⟩) (some 19),c] cm m
noncomputable abbrev returned (caller : Option FrameState) (cm : CallerMemory) (n b a r : Nat) (m : MemoryState) :=
  pushed caller 6 1 [.immediate (some (.scalar (word r))),slot n,slot b,slot a,.dead,.dead,.dead,.immediate none,.immediate none,.dead,.dead,.dead,.dead,.dead] cm m
variable (caller : Option FrameState)
abbrev em := LocalSlot.immediate none
abbrev dd := LocalSlot.dead
noncomputable abbrev beginAt (cm : CallerMemory) (n b a : Nat) :=
  pushed caller 0 0 [em,slot n,slot b,slot a,dd,dd,dd,em,em,dd,dd,dd,dd,dd] cm (entryMemoryWithCaller cm)
noncomputable abbrev after (cm : CallerMemory) (n b a k : Nat) :=
  pushed caller 3 0 [em,slot n,slot b,slot a,
    .immediate (some (.optionVal (some (.scalar (word k))))),dd,dd,em,em,dd,dd,dd,dd,dd] cm (entryMemoryWithCaller cm)

theorem leading (cm : CallerMemory) {n b a : Nat} (hb : b ≤ limit) (ha : a ≤ limit) :
    RunsToV2 (forLayer caller) (beginAt caller cm n b a)
      (pushed caller 1 0 [em,slot n,slot b,slot a,.immediate (some (Proof.quotient a b)),
         em,em,em,em,dd,dd,dd,dd,dd] cm (entryMemoryWithCaller cm)) := by
  cases caller <;> exact RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ ha) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hb) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
      (checked (entryMemoryWithCaller cm) ha hb)
      (writePlaceV2_immediate_ok (quotient_ok b ha) rfl rfl)) <| .refl _

theorem zeroEnd {cm : CallerMemory}
    {n a : Nat} (hn : n ≤ limit) (ha : a ≤ limit) :
    RunsToV2 (forLayer caller) (beginAt caller cm n 0 a) (returned caller cm n 0 a n (entryMemoryWithCaller cm)) := by
  refine runsToV2_trans (leading caller cm (b:=0) (by decide) ha) ?_
  cases caller <;> exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step (evalStepV2_assign_local_callers (callers := _) (v := .scalar ⟨.isize,true,BitVec.ofNat 128 0⟩) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_scalar_callers (callers := _) (sv := ⟨.isize,true,BitVec.ofNat 128 0⟩) (target := 2) rfl rfl rfl rfl rfl rfl rfl) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hn) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
     .refl _

theorem someStart (cm : CallerMemory) {n b a : Nat} (hb : b ≤ limit) (ha : a ≤ limit) (nz : b ≠ 0) :
    RunsToV2 (forLayer caller) (beginAt caller cm n b a) (after caller cm n b a (a/b)) := by
  refine runsToV2_trans (leading caller cm hb ha) ?_
  simp only [Proof.quotient, ite_eq_right (fun e => False.elim (nz e))]
  cases caller <;> exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step (evalStepV2_assign_local_callers (callers := _) (v := .scalar ⟨.isize,true,BitVec.ofNat 128 1⟩) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step (evalStepV2_switchInt_scalar_callers (callers := _) (sv := ⟨.isize,true,BitVec.ofNat 128 1⟩) (target := 3) rfl rfl rfl rfl rfl rfl rfl) <| .refl _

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
    RunsToV2 (forLayer caller) (after caller cm n b a k) (cmp caller cm n b a k (decide (k < n))) := by
  cases caller <;> exact RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (borrow cm hk rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (deref cm hk rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ hk) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hn) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (ltok hk hn))
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <| .refl _

noncomputable abbrev ending (cm : CallerMemory) (n b a k r : Nat) :=
  pushed caller 6 0 [slot r,slot n,slot b,slot a,.indirect (start cm),dd,dd,em,em,dd,dd,dd,dd,dd] cm (mem cm (pack k))

theorem finalStep {cm : CallerMemory}
    {n b a k r : Nat} :
    RunsToV2 (forLayer caller) (ending caller cm n b a k r) (returned caller cm n b a r (gone cm k)) := by
  cases caller <;> exact RunsToV2.step (evalStepV2_storageDead_callers (callers := _) rfl rfl rfl rfl rfl rfl (free cm k)) <|
     .refl _

theorem finish {cm : CallerMemory}
    {n b a k : Nat} (hn : n ≤ limit) (hk : k ≤ limit) :
    RunsToV2 (forLayer caller) (after caller cm n b a k) (returned caller cm n b a (min n k) (gone cm k)) := by
  refine runsToV2_trans (compared caller cm hn hk) ?_
  by_cases h : k < n
  · rw [decide_eq_true h, Nat.min_eq_right (Nat.le_of_lt h)]
    cases caller <;> exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (again cm hk rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ hk) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hk) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| finalStep _
  · rw [decide_eq_false h, Nat.min_eq_left (Nat.le_of_not_gt h)]
    cases caller <;> exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl (writePlaceDestV2_immediate_ok (chk _ hn) rfl rfl)) <|
      RunsToV2.step rfl <| finalStep _

noncomputable def later (cm : CallerMemory) (b a : Nat) :=
  if b = 0 then entryMemoryWithCaller cm else gone cm (a/b)

theorem moved (cm : CallerMemory) {n b a : Nat} (hn : n ≤ limit) (hb : b ≤ limit) (ha : a ≤ limit) :
    RunsToV2 (forLayer caller) (beginAt caller cm n b a)
      (returned caller cm n b a (Proof.layers n b a) (later cm b a)) := by
  by_cases z : b = 0
  · subst b
    exact zeroEnd caller hn ha
  · simp only [Proof.layers, later, ite_eq_right (fun e => False.elim (z e))]
    exact runsToV2_trans (someStart caller cm hb ha z)
      (finish caller hn (Nat.le_trans (Nat.div_le_self a b) ha))
end Proof

/- Return from the layer helper as a standalone entry. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem restored {cm : CallerMemory} (h : validCallerMemory cm = true)
    (ls : List LocalSlot) (b a : Nat) :
    extractReturnMemoryV2 cm (later cm b a) ls = cm := by
  unfold later
  split
  · exact extractReturnMemoryV2_entry_eq _ h
  · exact restore h _ _

theorem entry5 (q : Query) (hv : ValidEntryArgsV2 body_5 q) :
    WellFormedV2 (entryProgForBody program 5) q := by
  let ctx : BodyCtx := ⟨program,5,body_5⟩
  let cm := q.callerMem
  have hi := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc : checkArgsMatchV2 q.args [ty,ty,ty] = true := hv.2.1
  obtain ⟨_,_,e1,h1,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨_,_,e2,h2,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨_,_,e3,h3,hc⟩ := checkArgsMatchV2_cons_iff.mp hc
  obtain ⟨n,rfl,hn⟩ := unpack h1
  obtain ⟨b,rfl,hb⟩ := unpack h2
  obtain ⟨a,rfl,ha⟩ := unpack h3
  rw [e1,e2,e3,checkArgsMatchV2_nil_iff.mp hc] at hi
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.scalar (word (Proof.layers n b a)),cm⟩) hi
    (runsToV2_runsV2 (moved none cm hn hb ha) (runsV2_done
      (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (by rw [restored hv.1])))

end Live

/- Locate the actual caller allocation and prove alignment, liveness and size. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev refTy := MirTy.ref .shared ty_7
abbrev refSlot (p : PtrVal) := LocalSlot.immediate (some (.ptr p))
noncomputable abbrev region (a : Allocation) (p : PtrVal) :=
  (a.bytes.drop p.offsetBytes.toNat).take 96
noncomputable abbrev decoded (a : Allocation) (p : PtrVal) :=
  decodeValV2 profileV2TargetEndian ty_7 (region a p)

structure Located (m : MemoryState) (p : PtrVal) (aid : AllocId) (a : Allocation) : Prop where
  width : p.width = .isize
  provenance : p.allocId = some aid
  found : findAllocation aid m.allocations = some a
  live : a.live = true
  bounds : isInBounds a p.offsetBytes.toNat 96 = true
  align : isAligned a p.offsetBytes.toNat 3 = true
  size : a.bytes.length < 2^63

theorem allocSize {ls : List Allocation} {a : Allocation} {seen : List AllocId}
    (h : allocIdsValid seen ls = true) (mem : a ∈ ls) :
    a.bytes.length < 2^63 := by
  induction ls generalizing seen with
  | nil => cases mem
  | cons v vs ih =>
    rw [allocIdsValid] at h
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Nat.blt_eq.mp h.1.1.2
    · exact ih h.2 tail

noncomputable def validate (m : MemoryState) (p : PtrVal) : Except FaultKind Unit :=
  match p.allocId with
  | none => .error .undefined
  | some aid =>
    match findAllocation aid m.allocations with
    | none => .error .undefined
    | some a =>
      if !a.live || !isInBounds a p.offsetBytes.toNat 96 || !isAligned a p.offsetBytes.toNat 3 then
        .error .undefined
      else
        match decoded a p with
        | .ok (some v) => recOwnedValidFromV2 m false [aid] ty_7 v
        | .ok none => .error .undefined
        | .error k => .error k

theorem checkRef (m : MemoryState) (p : PtrVal) :
    refValidInMem m .shared ty_7 (.ptr p) = validate m p := by
  unfold validate
  cases h : p.allocId with
  | none =>
    unfold refValidInMem
    dsimp only
    rw [h]
    cases hb : Nat.beq p.offsetBytes.toNat 0 <;> rfl
  | some aid =>
    unfold refValidInMem
    dsimp only
    rw [h]
    rfl

theorem loc {cm : CallerMemory} {p : PtrVal} (hcm : validCallerMemory cm = true)
    (hw : p.width = .isize)
    (h : refsValidInMem (entryMemoryWithCaller cm) refTy (.ptr p) = true) :
    ∃ aid a v, Located (entryMemoryWithCaller cm) p aid a ∧ decoded a p = .ok (some v) := by
  rw [refsValidInMem,checkRef] at h
  unfold validate at h
  cases hp : p.allocId with
  | none => rw [hp] at h; cases h
  | some aid =>
    rw [hp] at h
    dsimp only at h
    cases hf : findAllocation aid (entryMemoryWithCaller cm).allocations with
    | none => rw [hf] at h; cases h
    | some a =>
      rw [hf] at h
      dsimp only at h
      cases hl : a.live with
      | false => rw [hl] at h; cases h
      | true =>
        rw [hl] at h
        cases hb : isInBounds a p.offsetBytes.toNat 96 with
        | false => rw [hb] at h; cases h
        | true =>
          rw [hb] at h
          cases ha : isAligned a p.offsetBytes.toNat 3 with
          | false => rw [ha] at h; cases h
          | true =>
            rw [ha] at h
            cases hd : decoded a p with
            | error e => rw [hd] at h; cases h
            | ok ov =>
              cases ov with
              | none => rw [hd] at h; cases h
              | some v =>
                exact ⟨aid,a,v,⟨hw,hp,hf,hl,hb,ha,allocSize hcm (findAllocation_mem hf)⟩,hd⟩

end Live

/- Invert the scalar and structure codecs on initialized memory. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem decInt {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian ty bs = .ok (some v)) :
    ∃ n : Nat, v = .scalar (word n) ∧ n ≤ limit := by
  change decodeVal profileV2TargetEndian ty bs = _ at h
  dsimp only [decodeVal,layoutOfTy,ty] at h
  split at h
  · cases h
  · cases he : initBytes? bs with
    | none => rw [he] at h; cases h
    | some raw =>
      rw [he] at h
      let b := BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)
      change (match evalConstLit ty (.scalar b) with
        | .ok w => Except.ok (some w)
        | .error k => Except.error k) = Except.ok (some v) at h
      dsimp only [evalConstLit,ty] at h
      by_cases e : truncateBits .isize b = b
      · simp only [e, bne_self_eq_false,Bool.false_eq_true,ite_false] at h
        cases h
        apply unpack
        have hw : ScalarVal.wf ⟨.isize,false,b⟩ = true := by
          change (truncateBits .isize b == b) = true
          rw [e]; simp
        change checkValV2 (.scalar ⟨.isize,false,b⟩) ty = true
        dsimp only [checkValV2,checkVal,Val.ty?]
        rw [hw]; rfl
      · rw [show (truncateBits .isize b != b) = true from bne_iff_ne.mpr e] at h
        cases h

theorem decBool {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian .bool bs = .ok (some v)) :
    ∃ b, v = .bool b := by
  change decodeVal profileV2TargetEndian .bool bs = _ at h
  dsimp only [decodeVal,layoutOfTy,ty] at h
  split at h
  · cases h
  · cases he : initBytes? bs with
    | none => rw [he] at h; cases h
    | some raw =>
      rw [he] at h
      let b := BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)
      change (match evalConstLit .bool (.scalar b) with
        | .ok w => Except.ok (some w)
        | .error k => Except.error k) = Except.ok (some v) at h
      cases ht : evalConstLit .bool (.scalar b) with
      | error k => rw [ht] at h; cases h
      | ok w =>
        rw [ht] at h; cases h
        dsimp only [evalConstLit] at ht
        split at ht
        · cases ht
        · split at ht
          · cases ht; exact ⟨_,rfl⟩
          · split at ht
            · cases ht; exact ⟨_,rfl⟩
            · cases ht

theorem fieldCons {bytes : List AllocByte} {o : Nat} {os : List Nat} {t : MirTy}
    {ts : List MirTy} {vs : List Val} {lay : LayoutData}
    (hl : layoutOfTyV2 t = some lay)
    (h : decodeStructFieldsV2 profileV2TargetEndian bytes (o::os) (t::ts) = .ok (some vs)) :
    ∃ v tail, vs = v :: tail ∧
      decodeValV2 profileV2TargetEndian t ((bytes.drop o).take lay.size) = .ok (some v) ∧
      decodeStructFieldsV2 profileV2TargetEndian bytes os ts = .ok (some tail) := by
  rw [decodeStructFieldsV2,hl] at h
  dsimp only at h
  cases hv : decodeValV2 profileV2TargetEndian t ((bytes.drop o).take lay.size) <;>
    cases ht : decodeStructFieldsV2 profileV2TargetEndian bytes os ts <;>
      rw [hv,ht] at h
  all_goals try cases h
  all_goals rename_i v tail
  all_goals cases v <;> cases tail <;> cases h
  exact ⟨_,_,rfl,rfl,rfl⟩

end Live

/- Relate the decoded footprint to bounded natural numbers and a Boolean. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem cap_ok (a : Nat) : Spec.sat a ≤ limit := Nat.min_le_left _ _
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
  mode : x.mode < 4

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

def tupleOf (x : Input) : Val := .tuple [.scalar (word x.fixed),.scalar (word x.layers),.scalar (word x.price),.scalar (word x.head),.scalar (word x.proxy),.scalar (word x.fp),.scalar (word x.int8),.scalar (word x.nv),.scalar (word x.basin),.scalar (word x.scratch),.scalar (word x.reserve),.bool x.flist]

structure Fields (bs : List AllocByte) (x : Input) : Prop where
  fixed : decodeValV2 profileV2TargetEndian ty ((bs.drop 0).take 8) = .ok (some (.scalar (word x.fixed)))
  layers : decodeValV2 profileV2TargetEndian ty ((bs.drop 8).take 8) = .ok (some (.scalar (word x.layers)))
  price : decodeValV2 profileV2TargetEndian ty ((bs.drop 16).take 8) = .ok (some (.scalar (word x.price)))
  head : decodeValV2 profileV2TargetEndian ty ((bs.drop 24).take 8) = .ok (some (.scalar (word x.head)))
  proxy : decodeValV2 profileV2TargetEndian ty ((bs.drop 32).take 8) = .ok (some (.scalar (word x.proxy)))
  fp : decodeValV2 profileV2TargetEndian ty ((bs.drop 40).take 8) = .ok (some (.scalar (word x.fp)))
  int8 : decodeValV2 profileV2TargetEndian ty ((bs.drop 48).take 8) = .ok (some (.scalar (word x.int8)))
  nv : decodeValV2 profileV2TargetEndian ty ((bs.drop 56).take 8) = .ok (some (.scalar (word x.nv)))
  basin : decodeValV2 profileV2TargetEndian ty ((bs.drop 64).take 8) = .ok (some (.scalar (word x.basin)))
  scratch : decodeValV2 profileV2TargetEndian ty ((bs.drop 72).take 8) = .ok (some (.scalar (word x.scratch)))
  reserve : decodeValV2 profileV2TargetEndian ty ((bs.drop 80).take 8) = .ok (some (.scalar (word x.reserve)))
  flist : decodeValV2 profileV2TargetEndian .bool ((bs.drop 88).take 1) = .ok (some (.bool x.flist))

theorem decodeAll {bs : List AllocByte} {v : Val}
    (hv : decodeValV2 profileV2TargetEndian ty_7 bs = .ok (some v))
    {f c t m : Nat} (hf : f ≤ limit) (hc : c ≤ limit) (ht : t ≤ limit) (hm : m < 4) :
    ∃ x : Input, x.free = f ∧ x.ctx = c ∧ x.seq = t ∧ x.mode = m ∧ v = tupleOf x ∧
      Bounds x ∧ Fields bs x := by
  let os : List Nat := [0,8,16,24,32,40,48,56,64,72,80,88]
  let ts : List MirTy := [ty,ty,ty,ty,ty,ty,ty,ty,ty,ty,ty,.bool]
  change (if !Nat.beq bs.length 96 then Except.error FaultKind.unsupported else
      match decodeStructFieldsV2 profileV2TargetEndian bs os ts with
      | .error k => Except.error k
      | .ok none => Except.ok none
      | .ok (some data) => Except.ok (some (Val.tuple data))) = Except.ok (some v) at hv
  split at hv
  · cases hv
  cases hd : decodeStructFieldsV2 profileV2TargetEndian bs os ts with
  | error k => rw [hd] at hv; cases hv
  | ok vs =>
    cases vs with
    | none => rw [hd] at hv; cases hv
    | some data =>
      rw [hd] at hv; cases hv
      dsimp only [os,ts] at hd
      obtain ⟨_,_,rfl,d0,hd1⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd
      obtain ⟨a0,rfl,h0⟩ := decInt d0
      obtain ⟨_,_,rfl,d1,hd2⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd1
      obtain ⟨a1,rfl,h1⟩ := decInt d1
      obtain ⟨_,_,rfl,d2,hd3⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd2
      obtain ⟨a2,rfl,h2⟩ := decInt d2
      obtain ⟨_,_,rfl,d3,hd4⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd3
      obtain ⟨a3,rfl,h3⟩ := decInt d3
      obtain ⟨_,_,rfl,d4,hd5⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd4
      obtain ⟨a4,rfl,h4⟩ := decInt d4
      obtain ⟨_,_,rfl,d5,hd6⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd5
      obtain ⟨a5,rfl,h5⟩ := decInt d5
      obtain ⟨_,_,rfl,d6,hd7⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd6
      obtain ⟨a6,rfl,h6⟩ := decInt d6
      obtain ⟨_,_,rfl,d7,hd8⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd7
      obtain ⟨a7,rfl,h7⟩ := decInt d7
      obtain ⟨_,_,rfl,d8,hd9⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd8
      obtain ⟨a8,rfl,h8⟩ := decInt d8
      obtain ⟨_,_,rfl,d9,hd10⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd9
      obtain ⟨a9,rfl,h9⟩ := decInt d9
      obtain ⟨_,_,rfl,d10,hd11⟩ := fieldCons (lay := ⟨8,3⟩) rfl hd10
      obtain ⟨a10,rfl,h10⟩ := decInt d10
      obtain ⟨_,_,rfl,d11,hd12⟩ := fieldCons (lay := ⟨1,0⟩) rfl hd11
      obtain ⟨a11,rfl⟩ := decBool d11
      rw [decodeStructFieldsV2] at hd12; cases hd12
      exact ⟨⟨f,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,c,t,m⟩,rfl,rfl,rfl,rfl,rfl,
        ⟨hf,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,hc,ht,hm⟩,
        ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩⟩

theorem toInput {x : Input} (h : Bounds x) :
    fromFootprint x.free x.ctx x.seq x.mode (tupleOf x) = some x := by
  dsimp only [fromFootprint,tupleOf]
  rw [vbits _ h.fixed,vbits _ h.layers,vbits _ h.price,vbits _ h.head,vbits _ h.proxy,vbits _ h.fp,vbits _ h.int8,vbits _ h.nv,vbits _ h.basin,vbits _ h.scratch,vbits _ h.reserve]

theorem refOk {m : MemoryState} {p : PtrVal} {aid : AllocId} {a : Allocation} {x : Input}
    (loc : Located m p aid a) (h : decoded a p = .ok (some (tupleOf x))) :
    refValidInMem m .shared ty_7 (.ptr p) = .ok () := by
  rw [checkRef]
  unfold validate
  rw [loc.provenance]
  dsimp only
  rw [loc.found]
  dsimp only
  rw [loc.live, loc.bounds, loc.align, h]
  rfl

end Live

/- The original shared reference remains usable after a temporary is deallocated. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

structure View (m : MemoryState) (p : PtrVal) (x : Input) : Prop where
  bounds : Bounds x
  witness : ∃ aid a, Located m p aid a ∧ decoded a p = .ok (some (tupleOf x)) ∧ Fields (region a p) x

variable {m : MemoryState} {p : PtrVal} {x : Input} {a : Allocation} {aid : AllocId}

theorem View.check (v : View m p x) : checkValV2 (.ptr p) refTy = true := by
  obtain ⟨_,_,loc,_⟩ := v.witness
  exact (checkValV2_ref_sized_iff rfl rfl).mpr ⟨_,rfl,loc.width⟩
theorem View.ok (v : View m p x) : refValidInMem m .shared ty_7 (.ptr p) = .ok () := by
  obtain ⟨_,_,loc,h,_⟩ := v.witness
  exact refOk loc h
theorem View.later {cm : CallerMemory} (v : View (entryMemoryWithCaller cm) p x)
    (b k : Nat) : View (Proof.later cm b k) p x := by
  unfold Proof.later
  split
  · exact v
  · obtain ⟨aid,a,l,h,f⟩ := v.witness
    have found : findAllocation aid (gone cm (k / b)).allocations = some a :=
      findAllocation_append_left (xs := cm.allocations) (ys := [deadAlloc cm (k / b)]) l.found
    exact ⟨v.bounds,aid,a,⟨l.width,l.provenance,found,l.live,l.bounds,l.align,l.size⟩,h,f⟩

theorem View.entry {cm : CallerMemory} (hcm : validCallerMemory cm = true)
    (hw : p.width = .isize)
    (h : refsValidInMem (entryMemoryWithCaller cm) refTy (.ptr p) = true)
    {f c t i : Nat} (hf : f ≤ limit) (hc : c ≤ limit) (ht : t ≤ limit) (hi : i < 4) :
    ∃ x : Input, x.free = f ∧ x.ctx = c ∧ x.seq = t ∧ x.mode = i ∧
      View (entryMemoryWithCaller cm) p x := by
  obtain ⟨aid,a,v,l,d⟩ := loc hcm hw h
  obtain ⟨x,ef,ec,et,ei,rfl,b,fs⟩ := decodeAll d hf hc ht hi
  exact ⟨x,ef,ec,et,ei,b,aid,a,l,d,fs⟩

theorem load {o n al : Nat} {t : MirTy} {v : Val} (l : Located m p aid a)
    (hl : layoutOfTyV2 t = some ⟨n,al⟩) (inside : o + n ≤ 96)
    (aligned : (al = 3 ∧ o % 8 = 0) ∨ al = 0)
    (d : decodeValV2 profileV2TargetEndian t (((region a p).drop o).take n) = .ok (some v)) :
    loadIndirectV2 m t ⟨aid,p.offsetBytes.toNat + o⟩ = .ok (some v) := by
  have hb := Nat.ble_eq.mp l.bounds
  have within : isInBounds a (p.offsetBytes.toNat + o) n = true := by
    apply Nat.ble_eq.mpr; omega
  have align : isAligned a (p.offsetBytes.toNat + o) al = true := by
    rcases aligned with ⟨rfl,ho⟩ | rfl
    · have ha := l.align
      change (Nat.ble 3 a.alignLog2 && Nat.beq (p.offsetBytes.toNat % 8) 0) = true at ha
      change (Nat.ble 3 a.alignLog2 && Nat.beq ((p.offsetBytes.toNat + o) % 8) 0) = true
      simp only [Bool.and_eq_true,Nat.beq_eq] at ha ⊢
      exact ⟨ha.1,by omega⟩
    · exact isAligned_zero _ _
  have r := readBytes_ok_of_alloc (m:=m) (place := ⟨aid,p.offsetBytes.toNat + o⟩)
    l.found l.live within align
  unfold region at d
  rw [List.drop_take,List.drop_drop,List.take_take,Nat.min_eq_left (by omega : n ≤ 96 - o)] at d
  unfold loadIndirectV2
  rw [hl]
  dsimp only
  rw [r]
  exact d

theorem projectRead {i o n al : Nat} {t : MirTy} {v : Val} (l : Located m p aid a)
    (hp : projectMemoryLayoutV2 ty_7 [.field i t] = .ok (t,o))
    (hu : underAlignedPlaceAlignV2 (.rawPtr .shared ty_7) [.deref,.field i t] = none)
    (hl : layoutOfTyV2 t = some ⟨n,al⟩) (inside : o + n ≤ 96)
    (aligned : (al = 3 ∧ o % 8 = 0) ∨ al = 0)
    (d : decodeValV2 profileV2TargetEndian t (((region a p).drop o).take n) = .ok (some v))
    (ls : List LocalSlot) :
    readDerefProjectedV2 ls m true ty_7 (refSlot p) [.field i t] =
      .ok (t,some v,ls,m) := by
  have h := load l hl inside aligned d
  have off : Nat.blt (p.offsetBytes.toNat + o) (Nat.pow 2 64) = true := by
    have hb := Nat.ble_eq.mp l.bounds
    have hs := l.size
    apply Nat.blt_eq.mpr
    change _ < 2^64
    omega
  unfold readDerefProjectedV2
  rw [show isUnsizedTy ty_7 = false from rfl, show layoutOfTyV2 ty_7 = some ⟨96,3⟩ from rfl]
  dsimp only [refSlot]
  rw [hp]
  dsimp only
  rw [hl]
  dsimp only
  rw [l.provenance]
  dsimp only
  rw [l.found]
  dsimp only
  rw [l.align,l.live,l.bounds,off]
  dsimp only [loadPlaceLeafAtV2]
  rw [hu]
  dsimp only
  rw [h]
  rfl

end Live

/- Read the twelve actual fields and reborrow the shared pointer. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
variable {ts : List MirTy} {ls : List LocalSlot} {j : Nat}
  {m : MemoryState} {p : PtrVal} {x : Input}

theorem View.reborrow (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m refTy (.ref .shared ⟨j,[.deref]⟩) [] = .ok (.ptr p,ls,m) := by
  change evalRefRvalueV2 ts ls m refTy .shared ⟨j,[.deref]⟩ [] = _
  dsimp only [evalRefRvalueV2]
  rw [ht,hs]
  dsimp only [refTy,refSlot]
  have h : refValidInMemWithVTables [] m .shared ty_7 (.ptr p) = .ok () := view.ok
  rw [h]
  rfl

theorem fieldEval {i : Nat} {t : MirTy} {v : Val}
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p))
    (read : readDerefProjectedV2 ls m true ty_7 (refSlot p) [.field i t] =
      .ok (t,some v,ls,m))
    (eq : MirTy.beq t t = true) :
    evalRvalueV2 ts ls m t (.use (.copy ⟨j,[.deref,.field i t]⟩)) [] =
      .ok (v,ls,m) := by
  have hr : readPlaceV2 ts ls m false ⟨j,[.deref,.field i t]⟩ = .ok (t,some v,ls,m) := by
    unfold readPlaceV2
    dsimp only
    rw [ht,hs]
    exact read
  dsimp only [evalRvalueV2,evalOperandToSlotV2]
  rw [hr]
  dsimp only
  rw [eq]
  rfl

theorem View.fixed (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 0 ty]⟩)) [] =
      .ok (.scalar (word x.fixed),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=0) (o:=0) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.fixed ls) rfl

theorem View.layers (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 1 ty]⟩)) [] =
      .ok (.scalar (word x.layers),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=1) (o:=8) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.layers ls) rfl

theorem View.price (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 2 ty]⟩)) [] =
      .ok (.scalar (word x.price),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=2) (o:=16) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.price ls) rfl

theorem View.head (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 3 ty]⟩)) [] =
      .ok (.scalar (word x.head),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=3) (o:=24) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.head ls) rfl

theorem View.proxy (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 4 ty]⟩)) [] =
      .ok (.scalar (word x.proxy),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=4) (o:=32) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.proxy ls) rfl

theorem View.fp (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 5 ty]⟩)) [] =
      .ok (.scalar (word x.fp),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=5) (o:=40) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.fp ls) rfl

theorem View.int8 (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 6 ty]⟩)) [] =
      .ok (.scalar (word x.int8),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=6) (o:=48) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.int8 ls) rfl

theorem View.nv (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 7 ty]⟩)) [] =
      .ok (.scalar (word x.nv),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=7) (o:=56) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.nv ls) rfl

theorem View.basin (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 8 ty]⟩)) [] =
      .ok (.scalar (word x.basin),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=8) (o:=64) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.basin ls) rfl

theorem View.scratch (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 9 ty]⟩)) [] =
      .ok (.scalar (word x.scratch),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=9) (o:=72) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.scratch ls) rfl

theorem View.reserve (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m ty (.use (.copy ⟨j,[.deref,.field 10 ty]⟩)) [] =
      .ok (.scalar (word x.reserve),ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=10) (o:=80) (n:=8) (al:=3) l
    rfl rfl rfl (by decide) (by decide) f.reserve ls) rfl

theorem View.flist (view : View m p x)
    (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hs : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m MirTy.bool (.use (.copy ⟨j,[.deref,.field 11 MirTy.bool]⟩)) [] =
      .ok (.bool x.flist,ls,m) := by
  obtain ⟨_,_,l,_,f⟩ := view.witness
  exact fieldEval ht hs (projectRead (i:=11) (o:=88) (n:=1) (al:=0) l
    rfl rfl rfl (by decide) (by decide) f.flist ls) rfl

end Live

/- Word arithmetic, typed tags and helper results. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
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

theorem eqok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    evalBinOp .eq (.scalar (word a)) (.scalar (word b)) = .ok (.bool (decide (a = b))) := by
  change Except.ok (Val.bool (decodeScalar (word a) == decodeScalar (word b))) = _
  rw [decode a ha,decode b hb]; by_cases h : a = b <;> simp [h] <;> omega
theorem mulok (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    execCoreCallWithMemOutcome m (.numSaturatingMul .isize false)
      [(ty,.scalar (word a)),(ty,.scalar (word b))] ty = .ok (.scalar (word (Spec.sat (a*b)))) m := by
  change CoreCallOutcome.ofExcept (call m (.numSaturatingMul .isize false) a b) = _
  rw [Word64.mul m a b ha hb]; rfl

theorem gtBinary {ts : List MirTy} {l l1 l2 : List LocalSlot} {m : MemoryState}
    {x y : Operand} {a b res : Val} {op : BinOp} {vs : List VTableDesc} {dst : MirTy}
    (hn : op = .eq ∨ op = .div ∨ op = .sub ∨ op = .lt ∨ op = .le ∨ op = .gt)
    (hx : evalPrimitiveOperandV2 ts l m x = .ok (a,l1,m))
    (hy : evalPrimitiveOperandV2 ts l1 m y = .ok (b,l2,m))
    (h : evalBinOp op a b = .ok res) :
    evalRvalueV2 ts l m dst (.binaryOp op x y) vs = .ok (res,l2,m) := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [evalRvalueV2]; rw [hx]; dsimp only; rw [hy]; dsimp only; rw [h])

theorem addok (m : MemoryState) {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    execCoreCallWithMemOutcome m (.numSaturatingAdd .isize false)
      [(ty,.scalar (word a)),(ty,.scalar (word b))] ty = .ok (.scalar (word (Spec.sat (a+b)))) m := by
  change CoreCallOutcome.ofExcept (call m (.numSaturatingAdd .isize false) a b) = _
  rw [Word64.add m a b ha hb]; rfl

theorem gtok {a b : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    evalBinOp .gt (.scalar (word a)) (.scalar (word b)) = .ok (.bool (decide (b < a))) := by
  change Except.ok (Val.bool (decide (decodeScalar (word b) < decodeScalar (word a)))) = _
  rw [decode a ha,decode b hb]; simp

abbrev bs (b : Bool) := LocalSlot.immediate (some (.bool b))
abbrev unitS := LocalSlot.immediate (some .unit)
abbrev modeS (i : Nat) := LocalSlot.immediate (some (.enumVal modeTy i))
abbrev tierS (i : Nat) := LocalSlot.immediate (some (.enumVal tierTy i))
abbrev fr (i b s : Nat) (ls : List LocalSlot) (dst : Option Place) (t : Option Nat)
    (fs : List FrameState) (cm : CallerMemory) (m : MemoryState) :=
  stackStateV2 (callFrameV2 i b s ls dst t :: fs) cm m

theorem modeCases {i : Nat} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
theorem tierCases {i : Nat} (h : i < 2) : i = 0 ∨ i = 1 := by omega

theorem modeChk {i : Nat} (h : i < 4) : checkValV2 (.enumVal modeTy i) ty_1 = true := by
  rcases modeCases h with rfl|rfl|rfl|rfl <;> rfl
theorem tierChk {i : Nat} (h : i < 2) : checkValV2 (.enumVal tierTy i) ty_0 = true := by
  rcases tierCases h with rfl|rfl <;> rfl

def unembed (x : Input) (i : Nat) := if i = 0 then x.head else x.proxy
def kv (x : Input) := Spec.sat (units x * rate x)
def supported (x : Input) : Bool :=
  decide (0 < rate x) || (decide (x.mode ≠ 3) && (decide (x.ctx = 0) || decide (x.seq = 0)))

theorem kvBound (x : Input) : kv x ≤ limit := cap_ok _
theorem unembedBound {x : Input} (h : Bounds x) (i : Nat) : unembed x i ≤ limit := by
  unfold unembed; split; exact h.head; exact h.proxy

end Live

/- Output head selection (body 4). -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem headTrace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    {i : Nat} (hi : i < 2) :
    RunsToV2 (entryProgForBody program e)
      (fr 4 0 0 [em,refSlot p,tierS i,em] dst t fs cm m)
      (fr 4 4 0 [slot (unembed x i),refSlot p,tierS i,em] dst t fs cm m) := by
  rcases tierCases hi with rfl|rfl
  · cases fs <;> exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.head rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.head) rfl rfl)) <|
      RunsToV2.step rfl <| .refl _
  · cases fs <;> exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.proxy rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.proxy) rfl rfl)) <|
      RunsToV2.step rfl <| .refl _

end Live

/- KV footprint (body 2), including the per-sequence mode. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem kvPath0 (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 2 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 2 13 0 [slot (kv x),refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show kv x = Spec.sat (Spec.sat (x.ctx * x.seq) * x.fp) by simp [kv,rate,units,hm]]
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m v.bounds.ctx v.bounds.seq) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.fp rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.fp) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m (cap_ok _) v.bounds.fp) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem kvPath1 (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 1) :
    RunsToV2 (entryProgForBody program e)
      (fr 2 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 2 13 0 [slot (kv x),refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show kv x = Spec.sat (Spec.sat (x.ctx * x.seq) * x.int8) by simp [kv,rate,units,hm]]
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m v.bounds.ctx v.bounds.seq) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.int8 rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.int8) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m (cap_ok _) v.bounds.int8) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem kvPath2 (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 2) :
    RunsToV2 (entryProgForBody program e)
      (fr 2 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 2 13 0 [slot (kv x),refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show kv x = Spec.sat (Spec.sat (x.ctx * x.seq) * x.nv) by simp [kv,rate,units,hm]]
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m v.bounds.ctx v.bounds.seq) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.nv rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.nv) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m (cap_ok _) v.bounds.nv) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem kvPath3 (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 3) :
    RunsToV2 (entryProgForBody program e)
      (fr 2 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 3,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 2 13 0 [slot (kv x),refSlot p,slot x.ctx,slot x.seq,modeS 3,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show kv x = Spec.sat (x.seq * x.basin) by simp [kv,rate,units,hm]]
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.basin rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.basin) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m v.bounds.seq v.bounds.basin) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem kvTrace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x) :
    RunsToV2 (entryProgForBody program e)
      (fr 2 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 2 13 0 [slot (kv x),refSlot p,slot x.ctx,slot x.seq,modeS x.mode,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rcases modeCases v.bounds.mode with hm|hm|hm|hm <;> rw [hm]
  · exact kvPath0 e dst t fs cm v hm
  · exact kvPath1 e dst t fs cm v hm
  · exact kvPath2 e dst t fs cm v hm
  · exact kvPath3 e dst t fs cm v hm

end Live

/- Mode support (body 1), including both short-circuit tests. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem supportPath0T (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 0) (hctx : x.ctx = 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = true by simp [supported,rate,hm,hctx]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_true hctx] at cctx
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath0FT (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 0) (hctx : x.ctx ≠ 0) (hseq : x.seq = 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = true by simp [supported,rate,hm,hctx,hseq]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_false hctx] at cctx
  have cseq := eqok v.bounds.seq (b:=0) (by decide)
  rw [decide_eq_true hseq] at cseq
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cseq)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath0FF (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 0) (hctx : x.ctx ≠ 0) (hseq : x.seq ≠ 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 0,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = decide (0 < x.fp) by simp [supported,rate,hm,hctx,hseq]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_false hctx] at cctx
  have cseq := eqok v.bounds.seq (b:=0) (by decide)
  rw [decide_eq_false hseq] at cseq
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cseq)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.fp rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.fp) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (gtBinary (by simp) rfl rfl (gtok v.bounds.fp (b:=0) (by decide)))
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath1T (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 1) (hctx : x.ctx = 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = true by simp [supported,rate,hm,hctx]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_true hctx] at cctx
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath1FT (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 1) (hctx : x.ctx ≠ 0) (hseq : x.seq = 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = true by simp [supported,rate,hm,hctx,hseq]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_false hctx] at cctx
  have cseq := eqok v.bounds.seq (b:=0) (by decide)
  rw [decide_eq_true hseq] at cseq
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cseq)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath1FF (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 1) (hctx : x.ctx ≠ 0) (hseq : x.seq ≠ 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 1,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = decide (0 < x.int8) by simp [supported,rate,hm,hctx,hseq]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_false hctx] at cctx
  have cseq := eqok v.bounds.seq (b:=0) (by decide)
  rw [decide_eq_false hseq] at cseq
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cseq)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.int8 rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.int8) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (gtBinary (by simp) rfl rfl (gtok v.bounds.int8 (b:=0) (by decide)))
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath2T (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 2) (hctx : x.ctx = 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = true by simp [supported,rate,hm,hctx]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_true hctx] at cctx
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath2FT (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 2) (hctx : x.ctx ≠ 0) (hseq : x.seq = 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = true by simp [supported,rate,hm,hctx,hseq]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_false hctx] at cctx
  have cseq := eqok v.bounds.seq (b:=0) (by decide)
  rw [decide_eq_true hseq] at cseq
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cseq)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath2FF (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 2) (hctx : x.ctx ≠ 0) (hseq : x.seq ≠ 0) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 2,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = decide (0 < x.nv) by simp [supported,rate,hm,hctx,hseq]]
  have cctx := eqok v.bounds.ctx (b:=0) (by decide)
  rw [decide_eq_false hctx] at cctx
  have cseq := eqok v.bounds.seq (b:=0) (by decide)
  rw [decide_eq_false hseq] at cseq
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cctx)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl cseq)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.nv rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.nv) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (gtBinary (by simp) rfl rfl (gtok v.bounds.nv (b:=0) (by decide)))
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportPath3 (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    (hm : x.mode = 3) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS 3,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS 3,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [show supported x = decide (0 < x.basin) by simp [supported,rate,hm]]
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.basin rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.basin) rfl rfl)) <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (gtBinary (by simp) rfl rfl (gtok v.bounds.basin (b:=0) (by decide)))
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

theorem supportTrace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x) :
    RunsToV2 (entryProgForBody program e)
      (fr 1 0 0 [em,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 1 24 0 [bs (supported x),refSlot p,slot x.ctx,slot x.seq,modeS x.mode,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rcases modeCases v.bounds.mode with hm|hm|hm|hm <;> rw [hm]
  · by_cases hc : x.ctx = 0
    · exact supportPath0T e dst t fs cm v hm hc
    by_cases hs : x.seq = 0
    · exact supportPath0FT e dst t fs cm v hm hc hs
    exact supportPath0FF e dst t fs cm v hm hc hs
  · by_cases hc : x.ctx = 0
    · exact supportPath1T e dst t fs cm v hm hc
    by_cases hs : x.seq = 0
    · exact supportPath1FT e dst t fs cm v hm hc hs
    exact supportPath1FF e dst t fs cm v hm hc hs
  · by_cases hc : x.ctx = 0
    · exact supportPath2T e dst t fs cm v hm hc
    by_cases hs : x.seq = 0
    · exact supportPath2FT e dst t fs cm v hm hc hs
    exact supportPath2FF e dst t fs cm v hm hc hs
  · exact supportPath3 e dst t fs cm v hm

end Live

/- Call arguments, reference validity and disjointness. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

variable {m : MemoryState} {p : PtrVal} {x : Input}

theorem View.argsKV (v : View m p x) :
    checkArgsMatchV2 [.ptr p,val x.ctx,val x.seq,.enumVal modeTy x.mode] [refTy,ty,ty,ty_1] = true := by
  change (checkValV2 (.ptr p) refTy && (checkValV2 (.scalar (word x.ctx)) ty && (checkValV2 (.scalar (word x.seq)) ty && (checkValV2 (.enumVal modeTy x.mode) ty_1 && true)))) = true
  rw [v.check,chk _ v.bounds.ctx,chk _ v.bounds.seq,modeChk v.bounds.mode]; rfl

theorem View.refsKV (v : View m p x) :
    refsValidInMemList m [refTy,ty,ty,ty_1] [.ptr p,val x.ctx,val x.seq,.enumVal modeTy x.mode] = true := by
  have h : refsValidInMem m refTy (.ptr p) = true := by
    rw [refsValidInMem,v.ok]
  change (refsValidInMem m refTy (.ptr p) && true) = true
  rw [h]; rfl

theorem disjKV (m : MemoryState) (p : PtrVal) (x : Input) :
    spansPairwiseDisjoint (valueAccessSpansList m [refTy,ty,ty,ty_1] [.ptr p,val x.ctx,val x.seq,.enumVal modeTy x.mode]) = true := by
  change spansPairwiseDisjoint (refAccessSpans refTy (.ptr p) ++ []) = true
  rw [List.append_nil]; exact spansDisjoint_single

theorem View.argsHead (v : View m p x) {i : Nat} (hi : i < 2) :
    checkArgsMatchV2 [.ptr p,.enumVal tierTy i] [refTy,ty_0] = true := by
  change (checkValV2 (.ptr p) refTy && (checkValV2 (.enumVal tierTy i) ty_0 && true)) = true
  rw [v.check,tierChk hi]; rfl

theorem View.refsHead (v : View m p x) {i : Nat} :
    refsValidInMemList m [refTy,ty_0] [.ptr p,.enumVal tierTy i] = true := by
  have h : refsValidInMem m refTy (.ptr p) = true := by
    rw [refsValidInMem,v.ok]
  change (refsValidInMem m refTy (.ptr p) && true) = true
  rw [h]; rfl

theorem disjHead (m : MemoryState) (p : PtrVal) {i : Nat} :
    spansPairwiseDisjoint (valueAccessSpansList m [refTy,ty_0] [.ptr p,.enumVal tierTy i]) = true := by
  change spansPairwiseDisjoint (refAccessSpans refTy (.ptr p) ++ []) = true
  rw [List.append_nil]; exact spansDisjoint_single

theorem View.argsPlan (v : View m p x) {n i : Nat} (hn : n ≤ limit) (hi : i < 2) :
    checkArgsMatchV2 [.ptr p,val x.ctx,val x.seq,val n,.enumVal tierTy i,.enumVal modeTy x.mode] [refTy,ty,ty,ty,ty_0,ty_1] = true := by
  change (checkValV2 (.ptr p) refTy && (checkValV2 (.scalar (word x.ctx)) ty && (checkValV2 (.scalar (word x.seq)) ty && (checkValV2 (.scalar (word n)) ty && (checkValV2 (.enumVal tierTy i) ty_0 && (checkValV2 (.enumVal modeTy x.mode) ty_1 && true)))))) = true
  rw [v.check,chk _ v.bounds.ctx,chk _ v.bounds.seq,chk _ hn,tierChk hi,modeChk v.bounds.mode]; rfl

theorem View.refsPlan (v : View m p x) {i n : Nat} :
    refsValidInMemList m [refTy,ty,ty,ty,ty_0,ty_1] [.ptr p,val x.ctx,val x.seq,val n,.enumVal tierTy i,.enumVal modeTy x.mode] = true := by
  have h : refsValidInMem m refTy (.ptr p) = true := by
    rw [refsValidInMem,v.ok]
  change (refsValidInMem m refTy (.ptr p) && true) = true
  rw [h]; rfl

theorem disjPlan (m : MemoryState) (p : PtrVal) (x : Input) {i n : Nat} :
    spansPairwiseDisjoint (valueAccessSpansList m [refTy,ty,ty,ty,ty_0,ty_1] [.ptr p,val x.ctx,val x.seq,val n,.enumVal tierTy i,.enumVal modeTy x.mode]) = true := by
  change spansPairwiseDisjoint (refAccessSpans refTy (.ptr p) ++ []) = true
  rw [List.append_nil]; exact spansDisjoint_single

end Live

/- Total bytes (body 3), including both nested calls and saturation order. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

def cost (x : Input) (n i : Nat) :=
  Spec.sat (Spec.sat (base x + unembed x i) + Spec.sat (n * x.price))

theorem costBound (x : Input) (n i : Nat) : cost x n i ≤ limit := cap_ok _

theorem costOrder (x : Input) (n i : Nat) : cost x n i =
    Spec.sat (Spec.sat (Spec.sat (Spec.sat (Spec.sat (x.fixed + Spec.sat (n * x.price)) +
      unembed x i) + kv x) + x.scratch) + x.reserve) := by
  unfold cost base kv Spec.sat
  omega

theorem planTrace (e : Nat) (dst : Option Place) (t : Option Nat) (fs : List FrameState)
    (cm : CallerMemory) {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    {n i : Nat} (hn : n ≤ limit) (hi : i < 2) :
    RunsToV2 (entryProgForBody program e)
      (fr 3 0 0 [em,refSlot p,slot x.ctx,slot x.seq,slot n,tierS i,modeS x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m)
      (fr 3 8 2 [slot (cost x n i),refSlot p,slot x.ctx,slot x.seq,slot n,tierS i,modeS x.mode,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd] dst t fs cm m) := by
  rw [costOrder]
  cases fs <;> (
    exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.fixed rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.fixed) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ hn) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.price rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.price) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (mulok m hn v.bounds.price) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (addok m v.bounds.fixed (cap_ok _)) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.reborrow rfl rfl)
        (writePlaceDestV2_immediate_ok v.check rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (tierChk hi) rfl rfl)) <|
      RunsToV2.step (evalStepV2_call_ok_imm (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl (v.argsHead hi) (v.refsHead (i:=i)) (disjHead m p (i:=i)) rfl rfl rfl rfl) <|
      runsToV2_trans (headTrace e (some ⟨15,[]⟩) (some 3) (_::_) cm v hi) <|
      RunsToV2.step (evalStepV2_return_call_ok (rest := _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk _ (unembedBound v.bounds i)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (addok m (cap_ok _) (unembedBound v.bounds i)) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.reborrow rfl rfl)
        (writePlaceDestV2_immediate_ok v.check rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
      RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl rfl
        (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
      RunsToV2.step (evalStepV2_call_ok_imm (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl (v.argsKV) (v.refsKV) (disjKV m p x) rfl rfl rfl rfl) <|
      runsToV2_trans (kvTrace e (some ⟨18,[]⟩) (some 5) (_::_) cm v) <|
      RunsToV2.step (evalStepV2_return_call_ok (rest := _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk _ (kvBound x)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (addok m (cap_ok _) (kvBound x)) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.scratch rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.scratch) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (addok m (cap_ok _) v.bounds.scratch) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
      RunsToV2.step (evalStepV2_assign_local_callers (callers := _) rfl rfl rfl rfl (v.reserve rfl rfl)
        (writePlaceDestV2_immediate_ok (chk _ v.bounds.reserve) rfl rfl)) <|
      RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := _) rfl rfl rfl rfl rfl rfl rfl rfl
        (addok m (cap_ok _) v.bounds.reserve) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
      RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _
  )

end Live

/- Well-formedness from arbitrary valid entries of bodies 1 through 4. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem entry4 (q : Query) (hv : ValidEntryArgsV2 body_4 q) :
    WellFormedV2 (entryProgForBody program 4) q := by
  let ctx : BodyCtx := ⟨program,4,body_4⟩
  have init := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc0 : checkArgsMatchV2 q.args [refTy,ty_0] = true := hv.2.1
  have hr0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) [refTy,ty_0] q.args = true := hv.2.2.1
  obtain ⟨_,_,e0,h0,hc1⟩ := checkArgsMatchV2_cons_iff.mp hc0
  obtain ⟨p,rfl,hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h0
  obtain ⟨_,_,e1,h1,hc2⟩ := checkArgsMatchV2_cons_iff.mp hc1
  obtain ⟨u,rfl⟩ := tag_inv h1
  have hu : u.val < 2 := u.isLt
  rw [e0,e1,checkArgsMatchV2_nil_iff.mp hc2] at init hr0
  have hr : refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) = true := by
    change (refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) && true) = true at hr0
    exact (Bool.and_eq_true _ _).mp hr0 |>.1
  obtain ⟨x,_,_,_,_,v⟩ := View.entry (f:=0) (c:=0) (t:=0) (i:=0) hv.1 hw hr
    (by decide) (by decide) (by decide) (by decide)
  have hruns := headTrace 4 none none [] q.callerMem v hu
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.scalar (word (unembed x u.val)),q.callerMem⟩) init
    (runsToV2_runsV2 hruns (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

theorem entry2 (q : Query) (hv : ValidEntryArgsV2 body_2 q) :
    WellFormedV2 (entryProgForBody program 2) q := by
  let ctx : BodyCtx := ⟨program,2,body_2⟩
  have init := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc0 : checkArgsMatchV2 q.args [refTy,ty,ty,ty_1] = true := hv.2.1
  have hr0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) [refTy,ty,ty,ty_1] q.args = true := hv.2.2.1
  obtain ⟨_,_,e0,h0,hc1⟩ := checkArgsMatchV2_cons_iff.mp hc0
  obtain ⟨p,rfl,hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h0
  obtain ⟨_,_,e1,h1,hc2⟩ := checkArgsMatchV2_cons_iff.mp hc1
  obtain ⟨c,rfl,hc⟩ := unpack h1
  obtain ⟨_,_,e2,h2,hc3⟩ := checkArgsMatchV2_cons_iff.mp hc2
  obtain ⟨t,rfl,ht⟩ := unpack h2
  obtain ⟨_,_,e3,h3,hc4⟩ := checkArgsMatchV2_cons_iff.mp hc3
  obtain ⟨i,rfl⟩ := tag_inv h3
  have hi : i.val < 4 := i.isLt
  rw [e0,e1,e2,e3,checkArgsMatchV2_nil_iff.mp hc4] at init hr0
  have hr : refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) = true := by
    change (refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) && true) = true at hr0
    exact (Bool.and_eq_true _ _).mp hr0 |>.1
  obtain ⟨x,_,ec,et,ei,v⟩ := View.entry (f:=0) hv.1 hw hr
    (by decide) hc ht hi
  rw [← ec,← et,← ei] at init
  have hruns := kvTrace 2 none none [] q.callerMem v
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.scalar (word (kv x)),q.callerMem⟩) init
    (runsToV2_runsV2 hruns (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

theorem entry1 (q : Query) (hv : ValidEntryArgsV2 body_1 q) :
    WellFormedV2 (entryProgForBody program 1) q := by
  let ctx : BodyCtx := ⟨program,1,body_1⟩
  have init := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc0 : checkArgsMatchV2 q.args [refTy,ty,ty,ty_1] = true := hv.2.1
  have hr0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) [refTy,ty,ty,ty_1] q.args = true := hv.2.2.1
  obtain ⟨_,_,e0,h0,hc1⟩ := checkArgsMatchV2_cons_iff.mp hc0
  obtain ⟨p,rfl,hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h0
  obtain ⟨_,_,e1,h1,hc2⟩ := checkArgsMatchV2_cons_iff.mp hc1
  obtain ⟨c,rfl,hc⟩ := unpack h1
  obtain ⟨_,_,e2,h2,hc3⟩ := checkArgsMatchV2_cons_iff.mp hc2
  obtain ⟨t,rfl,ht⟩ := unpack h2
  obtain ⟨_,_,e3,h3,hc4⟩ := checkArgsMatchV2_cons_iff.mp hc3
  obtain ⟨i,rfl⟩ := tag_inv h3
  have hi : i.val < 4 := i.isLt
  rw [e0,e1,e2,e3,checkArgsMatchV2_nil_iff.mp hc4] at init hr0
  have hr : refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) = true := by
    change (refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) && true) = true at hr0
    exact (Bool.and_eq_true _ _).mp hr0 |>.1
  obtain ⟨x,_,ec,et,ei,v⟩ := View.entry (f:=0) hv.1 hw hr
    (by decide) hc ht hi
  rw [← ec,← et,← ei] at init
  have hruns := supportTrace 1 none none [] q.callerMem v
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.bool (supported x),q.callerMem⟩) init
    (runsToV2_runsV2 hruns (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

theorem entry3 (q : Query) (hv : ValidEntryArgsV2 body_3 q) :
    WellFormedV2 (entryProgForBody program 3) q := by
  let ctx : BodyCtx := ⟨program,3,body_3⟩
  have init := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc0 : checkArgsMatchV2 q.args [refTy,ty,ty,ty,ty_0,ty_1] = true := hv.2.1
  have hr0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) [refTy,ty,ty,ty,ty_0,ty_1] q.args = true := hv.2.2.1
  obtain ⟨_,_,e0,h0,hc1⟩ := checkArgsMatchV2_cons_iff.mp hc0
  obtain ⟨p,rfl,hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h0
  obtain ⟨_,_,e1,h1,hc2⟩ := checkArgsMatchV2_cons_iff.mp hc1
  obtain ⟨c,rfl,hc⟩ := unpack h1
  obtain ⟨_,_,e2,h2,hc3⟩ := checkArgsMatchV2_cons_iff.mp hc2
  obtain ⟨t,rfl,ht⟩ := unpack h2
  obtain ⟨_,_,e3,h3,hc4⟩ := checkArgsMatchV2_cons_iff.mp hc3
  obtain ⟨n,rfl,hn⟩ := unpack h3
  obtain ⟨_,_,e4,h4,hc5⟩ := checkArgsMatchV2_cons_iff.mp hc4
  obtain ⟨u,rfl⟩ := tag_inv h4
  have hu : u.val < 2 := u.isLt
  obtain ⟨_,_,e5,h5,hc6⟩ := checkArgsMatchV2_cons_iff.mp hc5
  obtain ⟨i,rfl⟩ := tag_inv h5
  have hi : i.val < 4 := i.isLt
  rw [e0,e1,e2,e3,e4,e5,checkArgsMatchV2_nil_iff.mp hc6] at init hr0
  have hr : refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) = true := by
    change (refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) && true) = true at hr0
    exact (Bool.and_eq_true _ _).mp hr0 |>.1
  obtain ⟨x,_,ec,et,ei,v⟩ := View.entry (f:=0) hv.1 hw hr
    (by decide) hc ht hi
  rw [← ec,← et,← ei] at init
  have hruns := planTrace 3 none none [] q.callerMem v hn hu
  exact wellFormedV2_of_runsV2 (post := fun o => o = .returned ⟨.scalar (word (cost x n u.val)),q.callerMem⟩) init
    (runsToV2_runsV2 hruns (runsV2_done
      (evalStepV2_return_entry_ok hv.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl))

end Live

/- Encoding the plan structure and all three native result variants. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev planVal (k spill tier mode total : Nat) : Val :=
  .tuple [val k, val spill, .enumVal tierTy tier, .enumVal modeTy mode, val total]

theorem listPlan {k z i j n : Nat} (hk : k ≤ limit) (hz : z ≤ limit) (hi : i < 2) (hj : j < 4) (hn : n ≤ limit) :
    checkValV2List [val k,val z,.enumVal tierTy i,.enumVal modeTy j,val n] [ty,ty,ty_0,ty_1,ty] = true := by
  change (checkValV2 (.scalar (word k)) ty && (checkValV2 (.scalar (word z)) ty && (checkValV2 (.enumVal tierTy i) ty_0 && (checkValV2 (.enumVal modeTy j) ty_1 && (checkValV2 (.scalar (word n)) ty && true))))) = true
  rw [chk _ hk,chk _ hz,tierChk hi,modeChk hj,chk _ hn]; rfl

theorem validPlan {k z i j n : Nat} (hk : k ≤ limit) (hz : z ≤ limit) (hi : i < 2) (hj : j < 4) (hn : n ≤ limit) :
    checkValV2 (planVal k z i j n) ty_2 = true :=
  listPlan hk hz hi hj hn

theorem buildPlan {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {vs : List VTableDesc} {k z i j n : Nat}
    (h : evalArgOperandsV2 ts l m ops = .ok ([(ty,val k),(ty,val z),(ty_0,.enumVal tierTy i),(ty_1,.enumVal modeTy j),(ty,val n)],l1,m))
    (hk : k ≤ limit) (hz : z ≤ limit) (hi : i < 2) (hj : j < 4) (hn : n ≤ limit) :
    evalRvalueV2 ts l m ty_2 (.aggregateStruct ty_2 ops) vs = .ok (planVal k z i j n,l1,m) := by
  unfold evalRvalueV2
  dsimp only
  rw [h]
  dsimp only [argValues]
  change (if (!true || !checkValV2List [val k,val z,.enumVal tierTy i,.enumVal modeTy j,val n] [ty,ty,ty_0,ty_1,ty]) then
    Except.error FaultKind.unsupported else Except.ok (planVal k z i j n,l1,m)) = _
  rw [listPlan hk hz hi hj hn]
  rfl

theorem listAdmit {k z i j n : Nat} (hk : k ≤ limit) (hz : z ≤ limit) (hi : i < 2) (hj : j < 4) (hn : n ≤ limit) :
    checkValV2List [planVal k z i j n] [ty_2] = true := by
  change (checkValV2 (planVal k z i j n) ty_2 && true) = true
  rw [validPlan hk hz hi hj hn]; rfl

theorem validAdmit {k z i j n : Nat} (hk : k ≤ limit) (hz : z ≤ limit) (hi : i < 2) (hj : j < 4) (hn : n ≤ limit) :
    checkValV2 (admitted k z i j n) ty_6 = true :=
  listAdmit hk hz hi hj hn

theorem buildAdmit {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {vs : List VTableDesc} {k z i j n : Nat}
    (h : evalArgOperandsV2 ts l m ops = .ok ([(ty_2,planVal k z i j n)],l1,m))
    (hk : k ≤ limit) (hz : z ≤ limit) (hi : i < 2) (hj : j < 4) (hn : n ≤ limit) :
    evalRvalueV2 ts l m ty_6 (.aggregateAdtEnum ty_6 0 ops) vs = .ok (admitted k z i j n,l1,m) := by
  unfold evalRvalueV2
  dsimp only
  rw [h]
  dsimp only [argValues]
  change (if (!true || !checkValV2List [planVal k z i j n] [ty_2]) then
    Except.error FaultKind.unsupported else Except.ok (admitted k z i j n,l1,m)) = _
  rw [listAdmit hk hz hi hj hn]
  rfl

theorem listReject {k z : Nat} (hk : k ≤ limit) (hz : z ≤ limit) :
    checkValV2List [val k,val z] [ty,ty] = true := by
  change (checkValV2 (.scalar (word k)) ty && (checkValV2 (.scalar (word z)) ty && true)) = true
  rw [chk _ hk,chk _ hz]; rfl

theorem validReject {k z : Nat} (hk : k ≤ limit) (hz : z ≤ limit) :
    checkValV2 (Val.adtVal 1 (.tuple [val k,val z])) ty_6 = true :=
  listReject hk hz

theorem buildReject {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {vs : List VTableDesc} {k z : Nat}
    (h : evalArgOperandsV2 ts l m ops = .ok ([(ty,val k),(ty,val z)],l1,m))
    (hk : k ≤ limit) (hz : z ≤ limit) :
    evalRvalueV2 ts l m ty_6 (.aggregateAdtEnum ty_6 1 ops) vs = .ok (Val.adtVal 1 (.tuple [val k,val z]),l1,m) := by
  unfold evalRvalueV2
  dsimp only
  rw [h]
  dsimp only [argValues]
  change (if (!true || !checkValV2List [val k,val z] [ty,ty]) then
    Except.error FaultKind.unsupported else Except.ok (Val.adtVal 1 (.tuple [val k,val z]),l1,m)) = _
  rw [listReject hk hz]
  rfl

theorem listUnsupported {j : Nat} (hj : j < 4) :
    checkValV2List [.enumVal modeTy j] [ty_1] = true := by
  change (checkValV2 (.enumVal modeTy j) ty_1 && true) = true
  rw [modeChk hj]; rfl

theorem validUnsupported {j : Nat} (hj : j < 4) :
    checkValV2 (Val.adtVal 2 (.tuple [.enumVal modeTy j])) ty_6 = true :=
  listUnsupported hj

theorem buildUnsupported {ts : List MirTy} {l l1 : List LocalSlot} {m : MemoryState}
    {ops : List Operand} {vs : List VTableDesc} {j : Nat}
    (h : evalArgOperandsV2 ts l m ops = .ok ([(ty_1,.enumVal modeTy j)],l1,m))
    (hj : j < 4) :
    evalRvalueV2 ts l m ty_6 (.aggregateAdtEnum ty_6 2 ops) vs = .ok (Val.adtVal 2 (.tuple [.enumVal modeTy j]),l1,m) := by
  unfold evalRvalueV2
  dsimp only
  rw [h]
  dsimp only [argValues]
  change (if (!true || !checkValV2List [.enumVal modeTy j] [ty_1]) then
    Except.error FaultKind.unsupported else Except.ok (Val.adtVal 2 (.tuple [.enumVal modeTy j]),l1,m)) = _
  rw [listUnsupported hj]
  rfl

end Live

/- Block boundaries in the solver. The post-call memory retains a dead temporary for nonzero prices. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def selected (x : Input) := if host x then 1 else 0
def avail (x : Input) := x.free - floorBytes x
def used (x : Input) := Spec.sat (floorBytes x + Spec.sat (count x * x.price))

theorem baseOrder (x : Input) : base x =
    Spec.sat (Spec.sat (Spec.sat (x.fixed + kv x) + x.scratch) + x.reserve) := by
  unfold base kv Spec.sat
  omega

theorem baseBound (x : Input) : base x ≤ limit := cap_ok _
theorem fullBound (x : Input) : full x ≤ limit := cap_ok _
theorem floorBound (x : Input) : floorBytes x ≤ limit := cap_ok _
theorem availBound {x : Input} (h : Bounds x) : avail x ≤ limit :=
  Nat.le_trans (Nat.sub_le _ _) h.free
theorem countBound {x : Input} (h : Bounds x) : count x ≤ limit :=
  Nat.le_trans (layer_le _) h.layers
theorem spillBound {x : Input} (h : Bounds x) : x.layers - count x ≤ limit :=
  Nat.le_trans (Nat.sub_le _ _) h.layers
theorem usedBound (x : Input) : used x ≤ limit := cap_ok _
theorem selectedBound (x : Input) : selected x < 2 := by
  unfold selected; split <;> decide
theorem floorOrder (x : Input) :
    floorBytes x = Spec.sat (base x + unembed x (selected x)) := by
  unfold floorBytes unembed selected
  cases host x <;> rfl
theorem usedOrder (x : Input) : used x = cost x (count x) (selected x) := by
  unfold used cost; rw [floorOrder]
theorem countIsLayers (x : Input) :
    count x = Proof.layers x.layers x.price (avail x) := rfl

noncomputable abbrev postMem (cm : CallerMemory) (x : Input) := later cm x.price (avail x)

noncomputable def at0 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 0 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at1 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 1 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,unitS,bs (supported x),em,em,em,em,em,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at4 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 4 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,em,em,em,slot x.fixed,slot (kv x),em,em,em,em,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at7 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 7 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),em,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at8 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 8 13 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,unitS,bs (decide (full x ≤ x.free)),em,em,em,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at10 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 10 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,unitS,em,em,em,em,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at15 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 15 1 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,tierS (selected x),em,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at17 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 17 8 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,tierS (selected x),dd,dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,
    bs (decide (floorBytes x ≤ x.free)),em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at18 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 18 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,tierS (selected x),dd,dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,
    em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (entryMemoryWithCaller cm)

noncomputable def at19 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 19 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,tierS (selected x),dd,dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,
    em,dd,dd,slot (avail x),dd,dd,slot (count x),em,em,em,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (postMem cm x)

noncomputable def at20 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 20 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,tierS (selected x),dd,dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,
    em,dd,dd,slot (avail x),dd,dd,slot (count x),dd,dd,dd,slot (used x),em,em,
    em,em,em,em,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (postMem cm x)

noncomputable def at25 (x : Input) (p : PtrVal) (cm : CallerMemory) :=
  stateV2 (frameV2 0 25 0 [
    em,slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,slot (base x),dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,slot (full x),
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,tierS (selected x),dd,dd,dd,dd,slot (floorBytes x),dd,dd,dd,dd,
    em,dd,dd,slot (avail x),dd,dd,slot (count x),dd,dd,dd,slot (used x),dd,dd,
    dd,dd,dd,dd,unitS,em,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm (postMem cm x)

noncomputable def exitAt (x : Input) (p : PtrVal) (cm : CallerMemory) (m : MemoryState) (r : Val) :=
  stateV2 (frameV2 0 28 0 [
    .immediate (some r),slot x.free,refSlot p,slot x.ctx,slot x.seq,modeS x.mode,dd,dd,dd,dd,dd,dd,em,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,em,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,dd,
    dd,dd,dd,dd,dd,dd,dd,dd]) cm m

end Live

/- Mode test, unsupported return, KV call and base computation. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem testMode {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at0 x p cm)
      (at1 x p cm) := by
  let m := entryMemoryWithCaller cm
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.reborrow rfl rfl)
      (writePlaceDestV2_immediate_ok v.check rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (v.argsKV) (v.refsKV) (disjKV m p x) rfl rfl rfl rfl) <|
    runsToV2_trans (supportTrace 0 (some ⟨7,[]⟩) (some 1) (_::_) cm v) <|
    RunsToV2.step (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok rfl rfl rfl)) <| .refl _

theorem unsupportedMode {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (h : supported x = false) :
    RunsToV2 program (at1 x p cm)
      (exitAt x p cm (entryMemoryWithCaller cm) (Val.adtVal 2 (.tuple [.enumVal modeTy x.mode]))) := by
  unfold at1; rw [h]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (buildUnsupported rfl v.bounds.mode)
      (writePlaceDestV2_immediate_ok (validUnsupported v.bounds.mode) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _

theorem availableMode {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (h : supported x = true) :
    RunsToV2 program (at1 x p cm)
      (at4 x p cm) := by
  let m := entryMemoryWithCaller cm
  unfold at1; rw [h]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.fixed rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.fixed) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.reborrow rfl rfl)
      (writePlaceDestV2_immediate_ok v.check rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (v.argsKV) (v.refsKV) (disjKV m p x) rfl rfl rfl rfl) <|
    runsToV2_trans (kvTrace 0 (some ⟨18,[]⟩) (some 4) (_::_) cm v) <|
    RunsToV2.step (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk _ (kvBound x)) rfl rfl)) <| .refl _

theorem baseBytes {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at4 x p cm)
      (at7 x p cm) := by
  let m := entryMemoryWithCaller cm
  unfold at7; rw [baseOrder]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
      (addok m v.bounds.fixed (kvBound x)) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.scratch rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.scratch) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
      (addok m (cap_ok _) v.bounds.scratch) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.reserve rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.reserve) rfl rfl)) <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
      (addok m (cap_ok _) v.bounds.reserve) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <| .refl _

end Live

/- Full placement accepts equality. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem testFull {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at7 x p cm)
      (at8 x p cm) := by
  let m := entryMemoryWithCaller cm
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.reborrow rfl rfl)
      (writePlaceDestV2_immediate_ok v.check rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.layers rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.layers) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (v.argsPlan v.bounds.layers (by decide : 0 < 2)) (v.refsPlan (n:=x.layers) (i:=0)) (disjPlan m p x (n:=x.layers) (i:=0)) rfl rfl rfl rfl) <|
    runsToV2_trans (planTrace 0 (some ⟨25,[]⟩) (some 8) (_::_) cm v v.bounds.layers (by decide : 0 < 2)) <|
    RunsToV2.step (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk _ (costBound x x.layers 0)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (fullBound x)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.free) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (leok (fullBound x) v.bounds.free))
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <| .refl _

theorem acceptFull {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (h : full x ≤ x.free) :
    RunsToV2 program (at8 x p cm)
      (exitAt x p cm (entryMemoryWithCaller cm) (admitted x.layers 0 0 x.mode (full x))) := by
  unfold at8; rw [decide_eq_true h]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.layers rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.layers) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (fullBound x)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (buildPlan rfl v.bounds.layers (by decide : 0 ≤ limit) (by decide : 0 < 2) v.bounds.mode (fullBound x))
      (writePlaceDestV2_immediate_ok (validPlan v.bounds.layers (by decide : 0 ≤ limit) (by decide : 0 < 2) v.bounds.mode (fullBound x)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (buildAdmit rfl v.bounds.layers (by decide : 0 ≤ limit) (by decide : 0 < 2) v.bounds.mode (fullBound x))
      (writePlaceDestV2_immediate_ok (validAdmit v.bounds.layers (by decide : 0 ≤ limit) (by decide : 0 < 2) v.bounds.mode (fullBound x)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| .refl _

theorem trySpill {x : Input} {p : PtrVal} {cm : CallerMemory}
    (_v : View (entryMemoryWithCaller cm) p x) (h : ¬full x ≤ x.free) :
    RunsToV2 program (at8 x p cm)
      (at10 x p cm) := by
  unfold at8; rw [decide_eq_false h]
  exact RunsToV2.step rfl <| .refl _

end Live

/- The host tier requires both a strict saving and a non-FLIST model. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem View.flag {ts : List MirTy} {ls : List LocalSlot} {j : Nat}
    {m : MemoryState} {p : PtrVal} {x : Input} (v : View m p x)
    {b : Bool} (hb : x.flist = b) (ht : Trusted.MirSemantics.getElem? ts j = some refTy)
    (hl : Trusted.MirSemantics.getElem? ls j = some (refSlot p)) :
    evalRvalueV2 ts ls m .bool (.use (.copy ⟨j,[.deref,.field 11 .bool]⟩)) [] =
      .ok (.bool b,ls,m) := by
  rw [← hb]; exact v.flist ht hl

theorem flistHead {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (hf : x.flist = true) :
    RunsToV2 program (at10 x p cm)
      (at15 x p cm) := by
  have select : selected x = 0 := by simp [selected,host,hf]
  unfold at15; rw [select]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.flag hf rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _

theorem vramHead {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (hf : x.flist = false) (hh : ¬x.proxy < x.head) :
    RunsToV2 program (at10 x p cm)
      (at15 x p cm) := by
  have lt := ltok v.bounds.proxy v.bounds.head
  rw [decide_eq_false hh] at lt
  have select : selected x = 0 := by simp [selected,host,hf,hh]
  unfold at15; rw [select]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.flag hf rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.proxy rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.proxy) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.head rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.head) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl lt)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _

theorem hostHead {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (hf : x.flist = false) (hh : x.proxy < x.head) :
    RunsToV2 program (at10 x p cm)
      (at15 x p cm) := by
  have lt := ltok v.bounds.proxy v.bounds.head
  rw [decide_eq_true hh] at lt
  have select : selected x = 1 := by simp [selected,host,hf,hh]
  unfold at15; rw [select]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.flag hf rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.proxy rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.proxy) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.head rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.head) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl lt)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| .refl _

end Live

/- Check the minimum placement, including rejection. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem testFloor {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at15 x p cm)
      (at17 x p cm) := by
  let m := entryMemoryWithCaller cm
  unfold at17; rw [floorOrder]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (baseBound x)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.reborrow rfl rfl)
      (writePlaceDestV2_immediate_ok v.check rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (tierChk (selectedBound x)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (v.argsHead (selectedBound x)) (v.refsHead (i:=(selected x))) (disjHead m p (i:=(selected x))) rfl rfl rfl rfl) <|
    runsToV2_trans (headTrace 0 (some ⟨49,[]⟩) (some 16) (_::_) cm v (selectedBound x)) <|
    RunsToV2.step (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk _ (unembedBound v.bounds (selected x))) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_coreCall_contract_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl
      (addok m (baseBound x) (unembedBound v.bounds (selected x))) (writePlaceV2_immediate_ok (chk _ (cap_ok _)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (cap_ok (base x + unembed x (selected x)))) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.free) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (leok (cap_ok (base x + unembed x (selected x))) v.bounds.free))
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) <| .refl _

theorem reject {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (h : ¬floorBytes x ≤ x.free) :
    RunsToV2 program (at17 x p cm)
      (exitAt x p cm (entryMemoryWithCaller cm) (Val.adtVal 1 (.tuple [val (floorBytes x),val x.free]))) := by
  unfold at17; rw [decide_eq_false h]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (floorBound x)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.free) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (buildReject rfl (floorBound x) v.bounds.free)
      (writePlaceDestV2_immediate_ok (validReject (floorBound x) v.bounds.free) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _

theorem tryCount {x : Input} {p : PtrVal} {cm : CallerMemory}
    (_v : View (entryMemoryWithCaller cm) p x) (h : floorBytes x ≤ x.free) :
    RunsToV2 program (at17 x p cm)
      (at18 x p cm) := by
  unfold at17; rw [decide_eq_true h]
  exact RunsToV2.step rfl <| .refl _

end Live

/- Derive the arguments in locals 59–61, call the original body 5 and return to block 19. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem countPath {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) (h : floorBytes x ≤ x.free) :
    RunsToV2 program (at18 x p cm)
      (at19 x p cm) := by
  have checkedArgs : checkArgsMatchV2
      [val x.layers,val x.price,val (avail x)] [ty,ty,ty] = true := by
    change (checkValV2 (.scalar (word x.layers)) ty &&
      (checkValV2 (.scalar (word x.price)) ty &&
        (checkValV2 (.scalar (word (avail x))) ty && true))) = true
    rw [chk _ v.bounds.layers,chk _ v.bounds.price,chk _ (availBound v.bounds)]
    rfl
  have hk : Proof.layers x.layers x.price (avail x) ≤ limit := countBound v.bounds
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.free) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (floorBound x)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (subok v.bounds.free (floorBound x) h))
      (writePlaceDestV2_immediate_ok (chk _ (availBound v.bounds)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.layers rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.layers) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v.price rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.price) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (availBound v.bounds)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl checkedArgs rfl rfl rfl rfl rfl rfl) <|
    runsToV2_trans (moved (some _) cm v.bounds.layers v.bounds.price (availBound v.bounds)) <|
    RunsToV2.step (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk _ hk) rfl rfl)) <| .refl _

end Live

/- Recompute bytes after the layer call and construct the admitted plan. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem remainingCost {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at19 x p cm)
      (at20 x p cm) := by
  let m := postMem cm x
  have v2 : View m p x := v.later x.price (avail x)
  unfold at20; rw [usedOrder]
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v2.reborrow rfl rfl)
      (writePlaceDestV2_immediate_ok v2.check rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.ctx) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ v.bounds.seq) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (countBound v.bounds)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (tierChk (selectedBound x)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
    RunsToV2.step (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl (v2.argsPlan (countBound v.bounds) (selectedBound x)) (v2.refsPlan (n:=(count x)) (i:=(selected x))) (disjPlan m p x (n:=(count x)) (i:=(selected x))) rfl rfl rfl rfl) <|
    runsToV2_trans (planTrace 0 (some ⟨62,[]⟩) (some 20) (_::_) cm v2 (countBound v.bounds) (selectedBound x)) <|
    RunsToV2.step (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (writePlaceV2_immediate_ok (chk _ (costBound x (count x) (selected x))) rfl rfl)) <| .refl _

theorem skipDebug {x : Input} {p : PtrVal} {cm : CallerMemory}
    (_v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at20 x p cm)
      (at25 x p cm) := by
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| .refl _

theorem acceptPartial {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at25 x p cm)
      (exitAt x p cm (postMem cm x) (admitted (count x) (x.layers - count x) (selected x) x.mode (used x))) := by
  have v2 : View (postMem cm x) p x := v.later x.price (avail x)
  exact RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (countBound v.bounds)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (v2.layers rfl rfl)
      (writePlaceDestV2_immediate_ok (chk _ v2.bounds.layers) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (countBound v.bounds)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (binary_ok (by simp) rfl rfl (subok v.bounds.layers (countBound v.bounds) (layer_le x)))
      (writePlaceDestV2_immediate_ok (chk _ (spillBound v.bounds)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (tierChk (selectedBound x)) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (modeChk v.bounds.mode) rfl rfl)) <|
    RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok (chk _ (usedBound x)) rfl rfl)) <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (buildPlan rfl (countBound v.bounds) (spillBound v.bounds) (selectedBound x) v.bounds.mode (usedBound x))
      (writePlaceDestV2_immediate_ok (validPlan (countBound v.bounds) (spillBound v.bounds) (selectedBound x) v.bounds.mode (usedBound x)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step (evalStepV2_assign_local_callers (callers := []) rfl rfl rfl rfl (buildAdmit rfl (countBound v.bounds) (spillBound v.bounds) (selectedBound x) v.bounds.mode (usedBound x))
      (writePlaceDestV2_immediate_ok (validAdmit (countBound v.bounds) (spillBound v.bounds) (selectedBound x) v.bounds.mode (usedBound x)) rfl rfl)) <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <| RunsToV2.step rfl <|
    RunsToV2.step rfl <| .refl _

end Live

/- Join the four outcomes and prove caller memory restoration. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem noMode (x : Input) : supported x = false ↔
    rate x = 0 ∧ (x.mode = 3 ∨ (x.ctx ≠ 0 ∧ x.seq ≠ 0)) := by
  simp [supported]
  omega

theorem tierPath {x : Input} {p : PtrVal} {cm : CallerMemory}
    (v : View (entryMemoryWithCaller cm) p x) :
    RunsToV2 program (at10 x p cm) (at15 x p cm) := by
  cases hf : x.flist
  · by_cases hh : x.proxy < x.head
    · exact hostHead v hf hh
    · exact vramHead v hf hh
  · exact flistHead v hf

theorem whole {x : Input} {p : PtrVal} {cm : CallerMemory}
    (hv : validCallerMemory cm = true) (v : View (entryMemoryWithCaller cm) p x) :
    RunsV2 program (fun o => o = .returned ⟨solve x,cm⟩) (at0 x p cm) := by
  refine runsToV2_runsV2 (testMode v) ?_
  unfold solve
  split
  · rename_i h
    exact runsToV2_runsV2 (unsupportedMode v ((noMode x).mpr h))
      (runsV2_done (evalStepV2_return_entry_ok hv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl)
  rename_i ok
  have mode : supported x = true := by
    cases h : supported x with
    | false => exact False.elim (ok ((noMode x).mp h))
    | true => rfl
  refine runsToV2_runsV2 (availableMode v mode) (runsToV2_runsV2 (baseBytes v)
    (runsToV2_runsV2 (testFull v) ?_))
  split
  · rename_i yes
    exact runsToV2_runsV2 (acceptFull v yes)
      (runsV2_done (evalStepV2_return_entry_ok hv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl)
  rename_i low
  refine runsToV2_runsV2 (trySpill v low) (runsToV2_runsV2 (tierPath v)
    (runsToV2_runsV2 (testFloor v) ?_))
  split
  · rename_i small
    exact runsToV2_runsV2 (reject v (Nat.not_le_of_lt small))
      (runsV2_done (evalStepV2_return_entry_ok hv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl)
  rename_i enough
  have yes := Nat.le_of_not_gt enough
  refine runsToV2_runsV2 (tryCount v yes) (runsToV2_runsV2 (countPath v yes)
    (runsToV2_runsV2 (remainingCost v) (runsToV2_runsV2 (skipDebug v)
      (runsToV2_runsV2 (acceptPartial v) ?_))))
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (by rw [restored hv]; rfl)

end Live

/- Decode the query, prove the requested behavior and discharge every body obligation. -/
namespace Live
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2 Word64 Captured Proof Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

theorem correct (q : Query) (hv : ValidEntryArgsV2 body_0 q) :
    WellFormedV2 (entryProgForBody program 0) q ∧ Spec.goal program q := by
  let ctx : BodyCtx := ⟨program,0,body_0⟩
  have init := ctx.initStateV2_ok_frameV2 rfl (by decide) hv
  have hc0 : checkArgsMatchV2 q.args [ty,refTy,ty,ty,ty_1] = true := hv.2.1
  have hr0 : refsValidInMemList (entryMemoryWithCaller q.callerMem) [ty,refTy,ty,ty,ty_1] q.args = true := hv.2.2.1
  obtain ⟨_,_,e0,h0,hc1⟩ := checkArgsMatchV2_cons_iff.mp hc0
  obtain ⟨f,rfl,hf⟩ := unpack h0
  obtain ⟨_,_,e1,h1,hc2⟩ := checkArgsMatchV2_cons_iff.mp hc1
  obtain ⟨p,rfl,hw⟩ := (checkValV2_ref_sized_iff rfl rfl).mp h1
  obtain ⟨_,_,e2,h2,hc3⟩ := checkArgsMatchV2_cons_iff.mp hc2
  obtain ⟨c,rfl,hc⟩ := unpack h2
  obtain ⟨_,_,e3,h3,hc4⟩ := checkArgsMatchV2_cons_iff.mp hc3
  obtain ⟨t,rfl,ht⟩ := unpack h3
  obtain ⟨_,_,e4,h4,hc5⟩ := checkArgsMatchV2_cons_iff.mp hc4
  obtain ⟨i,rfl⟩ := tag_inv h4
  have hi : i.val < 4 := i.isLt
  unfold Spec.goal
  rw [e0,e1,e2,e3,e4,checkArgsMatchV2_nil_iff.mp hc5] at init hr0 ⊢
  have hr : refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) = true := by
    change (refsValidInMem (entryMemoryWithCaller q.callerMem) refTy (.ptr p) && true) = true at hr0
    exact (Bool.and_eq_true _ _).mp hr0 |>.1
  obtain ⟨x,ef,ec,et,ei,v⟩ := View.entry hv.1 hw hr
    hf hc ht hi
  rw [← ef,← ec,← et,← ei] at init ⊢
  obtain ⟨wf,beh⟩ := wellFormed_and_behaviorV2_of_runsV2 init (whole hv.1 v)
  obtain ⟨aid,a,l,d,_⟩ := v.witness
  refine ⟨wf,aid,a,tupleOf x,x,l.provenance,l.found,d,?_,beh⟩
  rw [vbits _ v.bounds.free, vbits _ v.bounds.ctx, vbits _ v.bounds.seq]
  exact toInput v.bounds
end Live

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Live Captured
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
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
            cases i with
            | zero => injection h with e; subst e; exact ⟨rfl,by decide,fun q hv _ => entry5 q hv⟩
            | succ i => cases h
end Proof
