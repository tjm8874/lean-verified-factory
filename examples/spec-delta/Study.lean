import Design
import ApprovalAcl
import BudgetLedger

namespace Study
-- A is the reference and B is the candidate. Both return true on permission.
def Weaker {α : Type} (a b : α → Bool) : Prop :=
  (∀ x, a x = true → b x = true) ∧ (∃ x, a x = false ∧ b x = true)

def Stronger {α : Type} (a b : α → Bool) : Prop :=
  (∀ x, b x = true → a x = true) ∧ (∃ x, a x = true ∧ b x = false)

def Mixed {α : Type} (a b : α → Bool) : Prop :=
  (∃ x, a x = false ∧ b x = true) ∧ (∃ x, a x = true ∧ b x = false)

abbrev Retry := Nat × Bool
def retry (x : Retry) := FactoryRules.canRetry x.1 x.2
def same (x : Retry) := x.2 && decide (x.1 ≤ 2)
def inclusive (x : Retry) := x.2 && decide (x.1 ≤ 3)
def noFlag (x : Retry) := decide (x.1 < 3)
def forbidOne (x : Retry) := retry x && decide (x.1 ≠ 1)
def cross (x : Retry) := decide (x.1 < 2)
def far (x : Retry) := retry x || decide (x.1 = 1000000)

theorem retryEquivalent : ∀ x, retry x = same x := by
  rintro ⟨n,flag⟩
  cases flag <;> simp [retry, FactoryRules.canRetry, same, Nat.lt_succ_iff]

theorem retryBoundary : Weaker retry inclusive := by
  refine ⟨?_, ⟨(3,true), by decide⟩⟩
  rintro ⟨n,flag⟩
  cases flag <;> simp [retry, FactoryRules.canRetry, inclusive]
  omega

theorem retryNoTemporary : Weaker retry noFlag := by
  refine ⟨?_, ⟨(0,false), by decide⟩⟩
  rintro ⟨n,flag⟩
  cases flag <;> simp [retry, FactoryRules.canRetry, noFlag]

theorem retryAddedCondition : Stronger retry forbidOne := by
  refine ⟨?_, ⟨(1,true), by decide⟩⟩
  intro x h
  exact (Bool.and_eq_true _ _ |>.mp h).1

theorem retryCross : Mixed retry cross :=
  ⟨⟨(0,false), by decide⟩, ⟨(2,true), by decide⟩⟩

theorem retryOutside : Weaker retry far := by
  refine ⟨?_, ⟨(1000000,true), by decide⟩⟩
  intro x h
  simp [far, h]

-- These five tests are the original examples in the published retry glossary.
theorem originalFiveAgree :
    [(0,true),(2,true),(3,true),(4,true),(0,false)].all
      (fun x => (retry x == forbidOne x) && (retry x == far x)) = true := by decide

theorem boundedAgreement : ∀ n : Fin 5, ∀ flag : Bool,
    retry (n.val,flag) = far (n.val,flag) := by decide

open LeanRein.BudgetLedger

abbrev Booking := TierBudget × Nat
def canReserve (x : Booking) := (tryReserveTier x.1 x.2).isSome
def ignoreReserved (x : Booking) := decide (x.1.spent + x.2 ≤ x.1.cap)
def strictCap (x : Booking) := decide (x.1.spent + x.1.reserved + x.2 < x.1.cap)

theorem booked (x : Booking) :
    canReserve x = true ↔ x.1.spent + x.1.reserved + x.2 ≤ x.1.cap := by
  unfold canReserve tryReserveTier
  split <;> simp_all

theorem reserveIgnored : Weaker canReserve ignoreReserved := by
  refine ⟨?_, ⟨(⟨1,0,1⟩,1), by decide⟩⟩
  intro x h
  rw [booked] at h
  simp only [ignoreReserved, decide_eq_true_eq]
  omega

theorem reserveStrict : Stronger canReserve strictCap := by
  refine ⟨?_, ⟨(⟨1,0,0⟩,1), by decide⟩⟩
  intro x h
  rw [booked]
  simp only [strictCap, decide_eq_true_eq] at h
  omega

open LeanRein.ApprovalAcl

structure Review where
  target : ActionScope
  risk : Nat
  factor : AssuranceLevel
  fresh : Bool
  visible : Bool

def approval (x : Review) :=
  validHighRiskApproval x.target x.risk x.factor x.fresh x.visible

def atThreshold (k : Nat) (x : Review) :=
  let diffOk :=
    if x.target == .trustCoreOverride then
      (x.factor == .hardwareBiometricVisualDiff) && x.visible && x.fresh
    else true
  let bioOk :=
    if decide (x.risk ≥ k) then x.factor.isHardwareBiometric && x.fresh else true
  diffOk && bioOk

theorem sameThreshold (x : Review) : approval x = atThreshold 7500 x := by rfl

theorem thresholdMonotone {i j : Nat} (h : i ≤ j) (x : Review) :
    atThreshold i x = true → atThreshold j x = true := by
  by_cases hi : x.risk ≥ i
  · by_cases hj : x.risk ≥ j <;> simp [atThreshold, hi, hj]
    <;> grind
  · have hj : ¬ x.risk ≥ j := by omega
    simp [atThreshold, hi, hj]

theorem approvalHigher : Weaker approval (atThreshold 7501) := by
  refine ⟨?_, ⟨⟨.toolCall,7500,.sessionToken,false,false⟩, by decide⟩⟩
  intro x
  rw [sameThreshold]
  exact thresholdMonotone (by decide) x

theorem approvalLower : Stronger approval (atThreshold 7499) := by
  refine ⟨?_, ⟨⟨.toolCall,7499,.sessionToken,false,false⟩, by decide⟩⟩
  intro x
  rw [sameThreshold]
  exact thresholdMonotone (by decide) x

-- Fixed, valid Factory audit fixture. Only the two limits vary.
abbrev Limits := Nat × Nat
def auditOk (x : Limits) := decide (15 ≤ x.1 ∧ 4 ≤ x.2)
def noFileCap (x : Limits) := decide (15 ≤ x.1)
def strictTotal (x : Limits) := decide (15 < x.1 ∧ 4 ≤ x.2)

theorem auditNoFileCap : Weaker auditOk noFileCap := by
  refine ⟨?_, ⟨(15,3), by decide⟩⟩
  intro x
  simp [auditOk, noFileCap]
  <;> grind

theorem auditStrict : Stronger auditOk strictTotal := by
  refine ⟨?_, ⟨(15,4), by decide⟩⟩
  intro x
  simp [auditOk, strictTotal]
  <;> omega

end Study
