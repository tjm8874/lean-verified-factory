import Client
open Trusted.MirAst Trusted.MirSemantics Captured Spec

/- Concrete tests of the *original* selected unit, with a nonzero offset
   into the caller allocation. Decode 64-bit words in little-endian order. -/
namespace Witness
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def bytes (cost : Nat) (flist fp : UInt8) : List AllocByte :=
  let fields : List Nat := [0,3,cost,2,0,fp.toNat,0,0,0,0,0]
  List.replicate 8 (.init 0xCC) ++
    fields.flatMap (fun v => (List.range 8).map (fun i => .init (v >>> (8 * i)).toUInt8)) ++
    [.init flist] ++ List.replicate 7 (.init 0)

def sample (free : Nat) (cost : Nat) (flist fp : UInt8) (len : Nat := 104) : Query :=
  ⟨[val free, .ptr ⟨some 1,8,.isize⟩,val 1,val 1,.enumVal modeTy 0],
    ⟨[⟨1,3,.shared,(bytes cost flist fp).take len,true⟩]⟩⟩

theorem short : ¬ValidEntryArgsV2 body_0 (sample 1 0 0 1 103) := by
  unfold ValidEntryArgsV2; decide

def observed (q : Query) (v : Val) : Prop :=
  WellFormedV2 (entryProgForBody program 0) q ∧
    BehaviorV2 (entryProgForBody program 0) q (.returned ⟨v,q.callerMem⟩)

theorem check (free : Nat) (cost : Nat) (flist fp : UInt8) (v : Val)
    (hv : ValidEntryArgsV2 body_0 (sample free cost flist fp))
    (he : (match decodeValV2 profileV2TargetEndian footprintTy
           ((((bytes cost flist fp).take 104).drop 8).take 96) with
        | .ok (some d) => (fromFootprint (BitVec.ofNat 128 free).toNat 1 1 0 d).map solve
        | _ => none) = some v) :
    observed (sample free cost flist fp) v := by
  have unit : UnitTheoremV2 ⟨program, specs⟩ := Proof.verify
  obtain ⟨_,_,_,_,_,_,_,b,hb,all⟩ := unit
  have e : some body_0 = some b := hb
  rw [← Option.some.inj e] at all
  obtain ⟨id,a,d,x,hid,ha,hd,hx,ret⟩ := all _ hv
  change some 1 = some id at hid
  obtain rfl := Option.some.inj hid
  change some _ = some a at ha
  obtain rfl := Option.some.inj ha
  change decodeValV2 profileV2TargetEndian footprintTy
    ((((bytes cost flist fp).take 104).drop 8).take 96) = .ok (some d) at hd
  change fromFootprint (BitVec.ofNat 128 free).toNat 1 1 0 d = some x at hx
  rw [hd] at he
  change (fromFootprint (BitVec.ofNat 128 free).toNat 1 1 0 d).map solve = some v at he
  rw [hx] at he
  obtain rfl := Option.some.inj he
  exact ⟨(Bridge.original _ hv).1,ret⟩

theorem freeLayers : observed (sample 1 0 0 1) (admitted 3 0 1 0 1) :=
  check 1 0 0 1 _ (by unfold ValidEntryArgsV2; decide) rfl

theorem partialHost : observed (sample 6 2 0 1) (admitted 2 1 1 0 5) :=
  check 6 2 0 1 _ (by unfold ValidEntryArgsV2; decide) rfl

theorem fullEqual : observed (sample 9 2 0 1) (admitted 3 0 0 0 9) :=
  check 9 2 0 1 _ (by unfold ValidEntryArgsV2; decide) rfl

theorem rejected : observed (sample 1 0 1 1) (.adtVal 1 (.tuple [val 3,val 1])) :=
  check 1 0 1 1 _ (by unfold ValidEntryArgsV2; decide) rfl

theorem unsupportedKV : observed (sample 1 0 0 0) (.adtVal 2 (.tuple [.enumVal modeTy 0])) :=
  check 1 0 0 0 _ (by unfold ValidEntryArgsV2; decide) rfl

def max64 := 18446744073709551615

theorem saturated : observed (sample max64 max64 0 1) (admitted 3 0 0 0 max64) :=
  check max64 max64 0 1 _ (by unfold ValidEntryArgsV2; decide) rfl

theorem belowSaturation :
    observed (sample (max64 - 1) max64 0 1) (admitted 0 3 1 0 1) :=
  check (max64 - 1) max64 0 1 _ (by unfold ValidEntryArgsV2; decide) rfl

#print axioms saturated
#print axioms belowSaturation
#print axioms freeLayers
#print axioms partialHost
#print axioms fullEqual
#print axioms rejected
#print axioms unsupportedKV
#print axioms short
end Witness
