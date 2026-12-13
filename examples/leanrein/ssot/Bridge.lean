import LeanRein.SSOTIr
import Live.Gen.Policy

open LeanRein.SSOTIr Go2Lean

namespace Factory

-- The wrapper produced by Go2Lean must return normally on both branches.
private theorem branch (p : Prop) [Decidable p] (b : Bool) (h : p ↔ b = true) :
    (if p then pure true else pure false : GoM Bool) = pure b := by
  cases b <;> simp_all

-- Only literals are encoded. Inputs range over all Go byte strings.
private def ops := peerBool fun s =>
  let bytes := s.toUTF8.data
  if h : bytes.size < 2^63 then (⟨bytes, h⟩ : GoString) else default

theorem connector (transport zone auth owner : GoString) :
    Live.Policy.IsValidPeerConnectorSpec transport zone auth owner =
    pure (isValidPeerConnectorSpec ops transport zone auth owner) := by
  unfold Live.Policy.IsValidPeerConnectorSpec
  apply branch
  simp only [isValidPeerConnectorSpec, ops, peerBool, peerAuthKinds, List.tail_cons,
    List.head!, List.foldl_cons, List.foldl_nil, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> rfl

theorem prepare (enabled : Bool) (transport zone inference channel run requester owner : GoString) :
    Live.Policy.CanPreparePeerDispatchEgress enabled transport zone inference channel run requester owner =
    pure (canPreparePeerDispatchEgress ops enabled transport zone inference channel run requester owner) := by
  unfold Live.Policy.CanPreparePeerDispatchEgress
  apply branch
  simp only [canPreparePeerDispatchEgress, ops, peerBool, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> rfl

theorem update (previous next : GoString) (same eligible : Bool) :
    Live.Policy.CanUpdatePeerDispatchEgress previous next same eligible =
    pure (canUpdatePeerDispatchEgress ops previous next same eligible) := by
  unfold Live.Policy.CanUpdatePeerDispatchEgress
  apply branch
  simp only [canUpdatePeerDispatchEgress, ops, peerBool, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] <;> rfl

theorem role (kind member required scope : GoString) :
    Live.Policy.CanDecideApprovalRole kind member required scope =
    pure (canDecideApprovalRoleSpec ops kind member required scope) := by
  unfold Live.Policy.CanDecideApprovalRole
  apply branch
  simp only [canDecideApprovalRoleSpec, isApprovalProtectedScope, approvalProtectedScopes,
    ops, peerBool, List.tail_cons, List.head!, List.foldl_cons, List.foldl_nil,
    Bool.not_eq_true', Bool.eq_false_iff, Ne, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> rfl

theorem interactive (status mode scope assurance : GoString) (risk : Int64)
    (owned bio visual : Bool) (length : Int64) (challenge : Bool) :
    Live.Policy.CanAuthorizeApprovalInteractive status mode scope assurance risk
      owned bio visual length challenge =
    pure (canAuthorizeApprovalInteractiveSpec ops status mode scope assurance
      (decide (risk ≥ Int64.ofNat approvalHighRiskBiometricBps)) owned bio visual
      (decide (length ≥ Int64.ofNat approvalMinProofLen)) challenge) := by
  unfold Live.Policy.CanAuthorizeApprovalInteractive
  apply branch
  simp only [canAuthorizeApprovalInteractiveSpec, isApprovalProtectedScope,
    approvalProtectedScopes, approvalBiometricAssurances, ops, peerBool, List.tail_cons,
    List.head!, List.foldl_cons, List.foldl_nil, Bool.not_eq_true', Bool.eq_false_iff, Ne,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> rfl

theorem delegated (mode scope assurance actions taint : GoString) (active hasRun : Bool) :
    Live.Policy.CanAuthorizeApprovalDelegated mode scope assurance actions taint active hasRun =
    pure (canAuthorizeApprovalDelegatedSpec ops mode scope assurance actions taint active hasRun) := by
  unfold Live.Policy.CanAuthorizeApprovalDelegated
  apply branch
  simp only [canAuthorizeApprovalDelegatedSpec, approvalDelegatedScopes, ops, peerBool,
    List.tail_cons, List.head!, List.foldl_cons, List.foldl_nil, Bool.not_eq_true',
    Bool.eq_false_iff, Ne, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> rfl

#print axioms connector
#print axioms prepare
#print axioms update
#print axioms role
#print axioms interactive
#print axioms delegated

end Factory
