import Lean

/- Only run on trusted projects. Free variables are abstracted before comparing
   hypothesis shapes. No local context id or pretty-printed name is persisted. -/
namespace JointInventory
open Lean Meta

private def shape (xs : Array Expr) (e : Expr) : String :=
  reprStr (e.consumeMData.abstract xs)

private def features (ty : Expr) : MetaM Json := forallTelescope ty fun xs body => do
  let mut guards := #[]
  let mut inputs := #[]
  let mut trivial := body.isConstOf `True
  for x in xs do
    let t ← inferType x
    if ← isProp t then
      guards := guards.push (shape xs t)
      if ← isDefEq t body then trivial := true
    else
      inputs := inputs.push (shape xs t)
  if body.isAppOfArity `Eq 3 || body.isAppOfArity `Iff 2 then
    if ← isDefEq body.appFn!.appArg! body.appArg! then trivial := true
  return Json.mkObj [
    ("arguments", toJson inputs), ("guards", toJson guards),
    ("head", toJson (body.getAppFn.constName?.map Name.toString)),
    ("conclusion", toJson (body.getUsedConstants.map Name.toString)),
    ("trivial", toJson trivial), ("proposition", toJson (shape xs body))]

def inventory (mods : Array Name) : MetaM Unit := do
  unless Lean.versionString == "4.36.0" do throwError "requires Lean 4.36.0"
  let env ← getEnv
  let mut rows := #[]
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "missing module"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some c := env.find? n | throwError "missing declaration"
      for ax in (← collectAxioms n) do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "unapproved axiom"
      if c.isAxiom then throwError "local axiom"
      if n.isInternal then continue
      match c with
      | .thmInfo t =>
        let uses := t.value.getUsedConstants.filter fun k =>
          (env.find? k).any fun d => d.isTheorem
        rows := rows.push (Json.arr #[toJson n.toString, ← features t.type,
          toJson (uses.map Name.toString)])
      | .defnInfo _ => rows := rows.push (Json.arr #[toJson n.toString, .null, .null])
      | _ => throwError "joint plans support definitions and theorems only: {n}"
  IO.println ("JOINT " ++ (Json.arr rows).compress)

end JointInventory
