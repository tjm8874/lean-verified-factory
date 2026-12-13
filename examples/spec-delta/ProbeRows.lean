import Study
import Lean

open Study LeanRein.BudgetLedger LeanRein.ApprovalAcl Lean

private def scan {α : Type} (id : String) (xs : List α)
    (a b : α → Bool) (describe : α → Json) : IO Unit := do
  let added := xs.filter fun x => !(a x) && b x
  let lost := xs.filter fun x => a x && !(b x)
  IO.println <| Json.compress <| Json.mkObj [
    ("case", toJson id), ("checked", toJson xs.length),
    ("added", toJson added.length), ("lost", toJson lost.length),
    ("first_added", toJson (added.head?.map describe)),
    ("first_lost", toJson (lost.head?.map describe)) ]

def main : IO Unit := do
  let retryInputs := [0,1,2,3,4,1000000].flatMap fun n => [(n,false),(n,true)]
  let tests : List (String × (Retry → Bool)) :=
    [("retryEquivalent",same),("retryBoundary",inclusive),("retryNoTemporary",noFlag),
     ("retryAddedCondition",forbidOne),("retryCross",cross),("retryOutside",far)]
  for (id,p) in tests do
    scan id retryInputs retry p fun (n,t) => Json.mkObj [("retried",toJson n),("temporary",toJson t)]
  let bookings : List Booking := [1,2,3].flatMap fun cap =>
    (List.range (cap+1)).flatMap fun spent =>
      (List.range (cap-spent+1)).flatMap fun held =>
        [1,2,3,4].map fun request => (⟨cap,spent,held⟩, request)
  let showBooking := fun ((b,q) : Booking) =>
    Json.mkObj [("cap",toJson b.cap),("spent",toJson b.spent),
                ("reserved",toJson b.reserved),("requested",toJson q)]
  scan "reserveIgnored" bookings canReserve ignoreReserved showBooking
  scan "reserveStrict" bookings canReserve strictCap showBooking
  let reviews : List Review := allActionScopes.flatMap fun target =>
    [7498,7499,7500,7501].flatMap fun r =>
      [AssuranceLevel.sessionToken,.deviceKey,.hardwareBiometric,.hardwareBiometricVisualDiff].flatMap fun factor =>
        [false,true].flatMap fun fresh =>
          [false,true].map fun visible => ⟨target,r,factor,fresh,visible⟩
  let showApproval := fun (x : Review) =>
    Json.mkObj [("scope",toJson x.target.toWire),("risk",toJson x.risk),
       ("fresh",toJson x.fresh),("assurance",toJson (reprStr x.factor)),("visible",toJson x.visible)]
  scan "approvalHigher" reviews approval (atThreshold 7501) showApproval
  scan "approvalLower" reviews approval (atThreshold 7499) showApproval
  let caps := [14,15,16].flatMap fun h => [3,4,5].map fun f => (h,f)
  let showLimits := fun ((h,f) : Limits) => Json.mkObj [("total",toJson h),("file",toJson f)]
  scan "auditNoFileCap" caps auditOk noFileCap showLimits
  scan "auditStrict" caps auditOk strictTotal showLimits
  for x in caps do
    IO.println <| Json.compress <| Json.mkObj [("limits", showLimits x),("allowed",toJson (auditOk x))]
