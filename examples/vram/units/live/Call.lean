import Stack
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Word64 Captured Proof
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev beforeK (other : Nat → LocalSlot) := (List.range 58).map other
abbrev afterArgs (other : Nat → LocalSlot) (tail : List LocalSlot) (result : LocalSlot) :=
  beforeK other ++ result :: .immediate none :: .immediate none :: .immediate none :: tail

/-- Real solver capture, conditional on the block 18 state. Under a
    nonzero price the borrow leaves a dead temporary in machine memory. -/
theorem layer_call (cm : CallerMemory) (other : Nat → LocalSlot)
    (tail : List LocalSlot) (n b a : Nat) (hn : n ≤ limit) (hb : b ≤ limit) (ha : a ≤ limit) :
    RunsToV2 program
      (stackStateV2 [frameV2 0 18 17 (beforeK other ++ .immediate none :: slot n :: slot b :: slot a :: tail)] cm (entryMemoryWithCaller cm))
      (stackStateV2 [frameV2 0 19 0 (afterArgs other tail (slot (Spec.layers n b a)))] cm (later cm b a)) := by
  let m := entryMemoryWithCaller cm
  have h1 := chk n hn
  have h2 := chk b hb
  have h3 := chk a ha
  let args := [Val.scalar (word n),.scalar (word b),.scalar (word a)]
  have matchesArgs : checkArgsMatchV2 args [ty,ty,ty] = true := by
    simp [args, checkArgsMatchV2, h1, h2, h3]
  let caller := frameV2 0 18 17 (afterArgs other tail (.immediate none))
  let callee := callFrameV2 5 0 0 (initLocalsLoop body_5 args 0 body_5.locals) (some ⟨58,[]⟩) (some 19)
  refine RunsToV2.step (s' := stackStateV2 [callee,caller] cm m)
    (evalStepV2_call_ok_imm (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl matchesArgs rfl rfl rfl rfl rfl rfl) ?_
  refine runsToV2_trans (moved caller cm hn hb ha) ?_
  have hk : Spec.layers n b a ≤ limit := by
    unfold Spec.layers
    split <;> omega
  exact RunsToV2.step (evalStepV2_return_call_ok (rest := []) rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (writePlaceV2_immediate_ok (chk _ hk) rfl rfl)) (.refl _)
#print axioms layer_call
