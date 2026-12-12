import Bridge
import Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Captured
open LeanSonic.Proofs.VramAdmission LeanSonic.Generated.VramAdmissionRustModel

namespace Bridge

/-- Read the twelve model fields in Rust declaration order. -/
def model (x : Spec.Input) : ModelFootprint :=
  ⟨x.fixed,x.layers,x.price,x.head,x.proxy,x.fp,x.int8,x.nv,x.basin,
    x.scratch,x.reserve,x.flist⟩

theorem inputOfDecode {v c n : Nat} {m : KvMode} {data : Val} {x : Spec.Input}
    (h : Spec.fromFootprint v c n (code m) data = some x) :
    x = input v (model x) c n m := by
  unfold Spec.fromFootprint at h
  split at h
  · cases h; rfl
  · cases h

/-- A downstream consumer of the checked selected-unit theorem.
    The actual bytes in the caller determine the model input. -/
theorem original (q : Query) (hv : ValidEntryArgsV2 body_0 q) :
    WellFormedV2 (entryProgForBody program 0) q ∧
    ∃ (v c n : ScalarVal) (p : PtrVal) (m : KvMode) (id : AllocId)
        (a : Allocation) (data : Val) (f : ModelFootprint),
      q.args = [.scalar v,.ptr p,.scalar c,.scalar n,.enumVal Spec.modeTy (code m)] ∧
      p.allocId = some id ∧ findAllocation id q.callerMem.allocations = some a ∧
      decodeValV2 profileV2TargetEndian Spec.footprintTy
        ((a.bytes.drop p.offsetBytes.toNat).take 96) = .ok (some data) ∧
      Spec.fromFootprint v.bits.toNat c.bits.toNat n.bits.toNat (code m) data =
        some (input v.bits.toNat f c.bits.toNat n.bits.toNat m) ∧
      BehaviorV2 (entryProgForBody program 0) q (.returned
        ⟨embed (rustSolveVramPlan v.bits.toNat f c.bits.toNat n.bits.toNat m),q.callerMem⟩) := by
  have unit : UnitTheoremV2 ⟨program, Spec.specs⟩ := Proof.verify
  obtain ⟨_,_,_,_,_,_,bodies,prop⟩ := unit
  have safe : BodyVerifiedV2 program 0 body_0 (Spec.specs.safety body_0.identity) :=
    bodies 0 body_0 rfl
  refine ⟨safe.2.2 q hv (by intro _; trivial),?_⟩
  obtain ⟨b,hb,all⟩ := prop
  have e : some body_0 = some b := hb
  rw [← Option.some.inj e] at all
  have hgoal := all q hv
  have args : checkArgsMatchV2 q.args [Word64.ty,Live.refTy,Word64.ty,Word64.ty,ty_1] = true :=
    hv.2.1
  obtain ⟨_,_,ev,hv',args⟩ := checkArgsMatchV2_cons_iff.mp args
  obtain ⟨_,_,ep,hp,args⟩ := checkArgsMatchV2_cons_iff.mp args
  obtain ⟨_,_,ec,hc,args⟩ := checkArgsMatchV2_cons_iff.mp args
  obtain ⟨_,_,en,hn,args⟩ := checkArgsMatchV2_cons_iff.mp args
  obtain ⟨_,_,ei,hi,args⟩ := checkArgsMatchV2_cons_iff.mp args
  obtain ⟨v,rfl,_⟩ := Proof.unpack hv'
  obtain ⟨p,rfl,_⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hp
  obtain ⟨c,rfl,_⟩ := Proof.unpack hc
  obtain ⟨n,rfl,_⟩ := Proof.unpack hn
  obtain ⟨i,rfl⟩ := Proof.tag_inv hi
  obtain ⟨m,hm⟩ : ∃ m : KvMode, i.val = code m := by
    rcases Live.modeCases i.isLt with h|h|h|h
    · exact ⟨.denseFp16,h⟩
    · exact ⟨.denseInt8,h⟩
    · exact ⟨.denseNvfp4,h⟩
    · exact ⟨.basinKv,h⟩
  have eq : q.args = [.scalar (Word64.word v),.ptr p,.scalar (Word64.word c),
      .scalar (Word64.word n),.enumVal Spec.modeTy (code m)] := by
    rw [ev,ep,ec,en,ei,checkArgsMatchV2_nil_iff.mp args,hm]
    rfl
  unfold Spec.goal at hgoal
  rw [eq] at hgoal
  obtain ⟨id,a,data,x,hid,ha,hd,hh,ret⟩ := hgoal
  have aligned := inputOfDecode hh
  refine ⟨_,_,_,p,m,id,a,data,model x,eq,hid,ha,hd,hh.trans (congrArg some aligned),?_⟩
  rw [aligned,align] at ret
  exact ret

#print axioms original
end Bridge
