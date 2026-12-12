import Spec
import Solver

open LeanSonic.Proofs.VramAdmission LeanSonic.Generated.VramAdmissionRustModel
open Trusted.MirSemantics

namespace Bridge
def code : KvMode → Nat
  | .denseFp16 => 0
  | .denseInt8 => 1
  | .denseNvfp4 => 2
  | .basinKv => 3

def input (v : Nat) (f : ModelFootprint) (c n : Nat) (m : KvMode) : Spec.Input :=
  ⟨v,f.fixedWeightsBytes,f.expertLayers,f.bytesPerExpertLayer,f.unembedBytes,
   f.certHeadProxyBytes,f.kvBytesPerTokenFp16,f.kvBytesPerTokenInt8,
   f.kvBytesPerTokenNvfp4,f.basinKvBytesPerSeq,f.peakScratchBytes,
   f.reserveBytes,f.isFlist,c,n,code m⟩

def embed : AdmissionResult → Val
  | .admitted p => Spec.admitted p.residentLayers p.spilledLayers
      (if p.unembedTier = .vram then 0 else 1) (code p.kvMode) p.totalUsedBytes
  | .rejected b v => .adtVal 1 (.tuple [Spec.val b,Spec.val v])
  | .unsupportedKvMode m => .adtVal 2 (.tuple [.enumVal Spec.modeTy (code m)])

theorem align (v : Nat) (f : ModelFootprint) (c n : Nat) (m : KvMode) :
    Spec.solve (input v f c n m) = embed (rustSolveVramPlan v f c n m) := by
  rw [← GeneratedSolver.all_fields]
  let x := input v f c n m
  have uns : (Spec.rate x = 0 ∧ (x.mode = 3 ∨ (x.ctx ≠ 0 ∧ x.seq ≠ 0))) ↔
      GeneratedSolver.unsupported f c n m = true := by
    cases m <;> simp [GeneratedSolver.unsupported, GeneratedSolver.rate, x,
      input, Spec.rate, code]
  have base : Spec.base x = GeneratedSolver.base f c n m := by
    cases m <;> simp [x, input, Spec.base, Spec.sat, Spec.units, Spec.rate, code,
      GeneratedSolver.base, GeneratedSolver.kv, GeneratedSolver.rate,
      rustSaturatingAdd, rustSaturatingMul, u64MaxNat, Nat.min_comm]
  have full : Spec.full x = GeneratedSolver.cost f c n m .vram f.expertLayers := by
    unfold Spec.full GeneratedSolver.cost
    rw [base]
    simp [x,input,Spec.sat,rustUnembedVramBytes,rustSaturatingAdd,rustSaturatingMul,
          u64MaxNat,Nat.min_comm]
  change Spec.solve x = _
  unfold Spec.solve GeneratedSolver.solve
  simp only [uns, full, show x.free = v from rfl]
  split
  · rfl
  split
  · rfl
  cases ht : Spec.host x <;>
    have ht' := ht <;>
    change (!f.isFlist && decide (f.certHeadProxyBytes < f.unembedBytes)) = _ at ht' <;>
    simp only [Spec.count, Spec.floorBytes, base, ht, ht', Bool.false_eq_true, ↓reduceIte] <;>
    simp only [x,input,GeneratedSolver.layers,GeneratedSolver.cost,Spec.sat,
      rustUnembedVramBytes,rustSaturatingAdd,rustSaturatingMul,u64MaxNat,Nat.min_comm] <;>
    split <;> rfl
#print axioms align
end Bridge
