import Lean
-- Appended to imports in a trusted Lake project. The initial environment is
-- the compiled target. No proof terms or source positions enter the digest.
open Lean

private partial def lockExpr : Expr → Json
  | .app f x => .arr #["app", lockExpr f, lockExpr x]
  | .lam _ t e b => .arr #["lam", toJson (reprStr b), lockExpr t, lockExpr e]
  | .forallE _ t e b => .arr #["all", toJson (reprStr b), lockExpr t, lockExpr e]
  | .letE _ t v e d => .arr #["let", lockExpr t, lockExpr v, lockExpr e, toJson d]
  | .proj n i e => .arr #["proj", toJson n.toString, toJson i, lockExpr e]
  | .mdata _ e => lockExpr e
  | e => .arr #["atom", toJson (reprStr e)]

private def ownedNames (mods : Array Name) : MetaM NameSet := do
  let env ← getEnv
  let mut owned : NameSet := {}
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      owned := owned.insert n
  return owned

private def resolveTarget (env : Environment) (mod : Name) (label : String) : MetaM Name := do
  let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
  let hits := env.header.moduleData[idx.toNat]!.constNames.filter fun n =>
    (n.toString == label || n.toString.endsWith ("." ++ label)) &&
    (env.find? n).any (fun c => c.isTheorem)
  unless hits.size == 1 do throwError "ambiguous or missing theorem {label}"
  return hits[0]!

private def lockGraph (mods : Array Name) (targets : Array (String × Name)) : MetaM Unit := do
  let env ← getEnv
  let owned ← ownedNames mods
  for (label, mod) in targets do
    let target ← resolveTarget env mod label
    let mut todo := #[target]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n || !owned.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "missing declaration {n}"
      todo := todo ++ c.type.getUsedConstants
      let payload ← match c with
        | .defnInfo d =>
          todo := todo ++ d.value.getUsedConstants
          pure (Json.arr #["def", lockExpr d.value])
        | .inductInfo d =>
          todo := todo ++ d.ctors.toArray ++ d.all.toArray
          pure (Json.arr #["ind", toJson (d.ctors.map Name.toString), toJson d.numParams])
        | .ctorInfo d => pure (Json.arr #["ctor", toJson d.cidx])
        | .thmInfo _ => pure (Json.str "theorem")
        | .recInfo d =>
          let mut rules := #[]
          for rule in d.rules do
            todo := todo ++ rule.rhs.getUsedConstants
            rules := rules.push (lockExpr rule.rhs)
          pure (Json.arr #["rec", Json.arr rules])
        | _ => throwError "unsupported local dependency {n}"
      IO.println ("LOCK_ROW " ++ (Json.arr #[toJson label, toJson n.toString,
        lockExpr c.type, payload]).compress)

-- Separate output channel. These edges must never enter LOCK_ROW.
private def depKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .defnInfo _ => "definition"
  | _ => "other"

private def proofGraph (mods : Array Name) (targets : Array (String × Name)) : MetaM Unit := do
  let env ← getEnv
  let mut count := 0
  let mut external : NameSet := {}
  let owned ← ownedNames mods
  for (label, mod) in targets do
    let target ← resolveTarget env mod label
    IO.println ("DEP_ROOT " ++ (toJson (label, target.toString)).compress)
  for n in owned do
    let some c := env.find? n | throwError "missing dependency {n}"
    let spec := c.type.getUsedConstants
    let body := match c with
      | .thmInfo t => t.value.getUsedConstants
      | .defnInfo d => d.value.getUsedConstants
      | _ => #[]
    let predicate ← Meta.forallTelescope c.type fun _ result => pure result.isProp
    for dep in spec ++ body do
      if !owned.contains dep then external := external.insert dep
    let symbol := !n.isInternal && (c.isTheorem || predicate)
    -- Opaque bodies are a boundary, but still carry kernel axiom obligations.
    let axioms ← if depKind c == "opaque" then collectAxioms n else pure #[]
    IO.println ("DEP_NODE " ++ (Json.arr #[toJson n.toString, toJson (depKind c),
      toJson symbol, toJson (spec.map Name.toString), toJson (body.map Name.toString),
      toJson (axioms.map Name.toString)]).compress)
    count := count + 1
  -- Imported declarations are frontier nodes. Include their kernel axiom
  -- requirements without expanding the entire standard library.
  for n in external do
    let some c := env.find? n | throwError "missing import {n}"
    let axs ← collectAxioms n
    IO.println ("DEP_IMPORT " ++ (Json.arr #[toJson n.toString, toJson (depKind c),
      toJson (axs.map Name.toString)]).compress)
  IO.println s!"DEP_DONE {count}"

-- Advisory change inventory. Unlike lockGraph, changes to proof terms must
-- invalidate consumers too. Never feed this output to specification locks.
private def changeGraph (mods : Array Name) (_ : Array (String × Name)) : MetaM Unit := do
  let env ← getEnv
  let owned ← ownedNames mods
  let mut count := 0
  for n in owned do
    let some c := env.find? n | throwError "missing declaration {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing owner {n}"
    let body := match c with
      | .thmInfo t => some t.value
      | .defnInfo d => some d.value
      | _ => none
    let deps := c.type.getUsedConstants ++ (body.map Expr.getUsedConstants).getD #[]
    let goal := c.type.getForallBody.consumeMData
    let (logical, existential) ← Meta.forallTelescopeReducing c.type fun _ result => do
      let result ← Meta.whnf result
      return (result.isProp || (← Meta.isProp result), result.isAppOf ``Exists)
    let computational := (body.map Expr.getUsedConstants).getD #[]
    let escapes := computational.filter fun d =>
      isNoncomputable env d || d == ``Classical.choice || d == ``Classical.choose
    -- Ask Lean for the parent only after freezing the imported declaration set.
    -- An authored theorem with a similar suffix is still part of the plan.
    let generated ← if c.isTheorem && owned.contains n.getPrefix &&
        (env.find? n.getPrefix).any (·.isDefinition) then
      withoutModifyingEnv do
        let names ← Meta.getEqnsFor? n.getPrefix
        pure (names.any (·.contains n))
      else pure false
    let audit := Json.mkObj [
      ("user_name", toJson (privateToUserName n).toString),
      ("logical", toJson logical),
      ("noncomputable", toJson (isNoncomputable env n)),
      ("escapes", toJson (escapes.map Name.toString)),
      ("body_deps", toJson (computational.map Name.toString)),
      ("conclusion", toJson (goal.getUsedConstants.map Name.toString)),
      ("public_theorem", toJson (c.isTheorem && !generated && !n.isInternal && !isPrivateName n)),
      ("existential", toJson existential)]
    IO.println ("CHANGE " ++ (Json.arr #[toJson n.toString,
      toJson env.header.moduleNames[idx.toNat]!.toString, toJson (depKind c),
      toJson (deps.map Name.toString), lockExpr c.type, (body.map lockExpr).getD Json.null, audit]).compress)
    count := count + 1
  IO.println ("CHANGE_DONE " ++ (toJson (versionString, count)).compress)
