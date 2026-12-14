import Lean
import Lean.Compiler.IR.EmitUtil

/- check_lean_native.py appends imports for the freshly compiled application here. -/
namespace FactoryNative
open Lean Meta

structure Link where
  rule : String
  caller : String
  theorems : Array String
  deriving FromJson

structure Request where
  module : String
  modules : Array String
  vendorModules : Array String
  rules : Array Link
  deriving FromJson

private def moduleOf (env : Environment) (n : Name) : Name := Id.run do
  let some idx := env.getModuleIdxFor? n | return .anonymous
  return env.header.moduleNames[idx.toNat]!

private def localDef (env : Environment) (mods : Array Name) (n : Name) : MetaM DefinitionVal := do
  unless mods.contains (moduleOf env n) do throwError "not an application definition: {n}"
  let some (.defnInfo d) := env.find? n | throwError "expected a definition: {n}"
  unless d.safety == .safe && !isNoncomputable env n do
    throwError "expected a safe computable definition: {n}"
  let some (.fdecl ..) := IR.findEnvDecl env n |
    throwError "missing compiled IR for {n}"
  return d

-- Walk full and partial applications after erasure, including generated closure bodies.
-- Do not infer reachability from imports, theorem proofs, names or source text.
private def irPath (env : Environment) (mods : Array Name) (caller rule : Name) :
    MetaM (Array Name) := do
  let mut queue := #[#[`main]]
  let mut seen := ({} : NameSet).insert `main
  let mut i := 0
  while i < queue.size do
    let path := queue[i]!
    i := i + 1
    let node := path.back!
    let some decl@(.fdecl ..) := IR.findEnvDecl env node | continue
    let calls := IR.collectUsedDecls env [decl]
    if node == caller then
      unless calls.contains rule do
        throwError "no compiled call from {caller} to {rule} (check @[noinline] and erasure)"
      return path.push rule
    for next in calls do
      if !seen.contains next && mods.contains (moduleOf env next) then
        seen := seen.insert next
        queue := queue.push (path.push next)
  throwError "no compiled path from main to {caller} (check @[noinline] and erasure)"

-- A partial function is opaque to the kernel. Keep those functions and vendored
-- code at the application boundary, even when hidden behind a local helper.
private def checkPolicy (env : Environment) (mods vendors : Array Name) (rule : Name) : MetaM Unit := do
  let mut queue := #[rule]
  let mut seen := ({} : NameSet).insert rule
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some d := env.find? n | throwError "missing policy dependency: {n}"
    if d.isUnsafe || d.isPartial || d matches .opaqueInfo .. then
      throwError "opaque, partial or unsafe policy dependency: {n}"
    let .defnInfo defn := d | continue
    for ref in defn.type.getUsedConstants ++ defn.value.getUsedConstants do
      if #[`IO, `EIO, `BaseIO, `ST, `EST, `IO.RealWorld].contains ref then
        throwError "keep IO outside the policy rule: {rule}"
      let mod := moduleOf env ref
      if vendors.contains mod then throwError "vendored policy dependency: {ref}"
      if mods.contains mod && !seen.contains ref then
        seen := seen.insert ref
        queue := queue.push ref

private def inspectLink (env : Environment) (mods vendors : Array Name) (link : Link) : MetaM Json := do
  let rule := link.rule.toName
  let caller := link.caller.toName
  let _ ← localDef env mods rule
  let c ← localDef env mods caller
  checkPolicy env mods vendors rule
  unless c.value.getUsedConstants.contains rule do
    throwError "{caller} does not directly reference {rule} in its definition"
  let path ← irPath env mods caller rule
  let mut proofs := #[]
  for item in link.theorems do
    let n := item.toName
    let some (.thmInfo thm) := env.find? n | throwError "expected a theorem: {n}"
    unless mods.contains (moduleOf env n) && thm.type.getUsedConstants.contains rule do
      throwError "expected a local theorem stating a property of {rule}: {n}"
    let statement ← ppExpr thm.type
    proofs := proofs.push (Json.mkObj [
      ("name", toJson item), ("statement", toJson statement.pretty),
      ("axioms", toJson ((← collectAxioms n).map Name.toString))])
  return Json.mkObj [
    ("rule", toJson link.rule), ("caller", toJson link.caller),
    ("rule_module", toJson (moduleOf env rule).toString),
    ("caller_module", toJson (moduleOf env caller).toString),
    ("ir_path", toJson (path.map Name.toString)), ("theorems", Json.arr proofs)]

#eval show MetaM Unit from do
  unless Lean.versionString == "4.36.0" do throwError "requires Lean 4.36.0"
  let some path ← IO.getEnv "FACTORY_NATIVE_INPUT" | throwError "missing audit input"
  let .ok req := Json.parse (← IO.FS.readFile path) >>= (fromJson? (α := Request))
    | throwError "invalid audit input"
  let env ← getEnv
  let mods := req.modules.map String.toName
  unless moduleOf env `main == req.module.toName do throwError "entry module does not own main"
  let _ ← localDef env mods `main
  let mut checked := 0
  let mut partials := #[]
  let mut ctorIndices := #[]
  let mut counts := #[]
  for mod in mods do
    let some idx := env.getModuleIdx? mod | throwError "missing module: {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    counts := counts.push (mod.toString, toJson names.size)
    for n in names do
      checked := checked + 1
      let some d := env.find? n | throwError "missing declaration: {n}"
      if d.isPartial then partials := partials.push n.toString
      if isExtern env n then throwError "external implementation in application: {n}"
      -- Lean generates T.ctorIdx._impl for multi-constructor inductive types.
      -- Require the inductive, the exact generated pair and an unsafe implementation.
      if let some impl := Compiler.getImplementedBy? env n then
        unless (isCtorIdxCore? env n).isSome && impl == n ++ `_impl &&
            (env.find? impl).any (·.isUnsafe) do
          throwError "runtime replacement in application: {n}"
        ctorIndices := ctorIndices.push n.toString
      if d.isUnsafe && !((isCtorIdxCore? env n.getPrefix).isSome &&
          Compiler.getImplementedBy? env n.getPrefix == some n) then
        throwError "unsafe application declaration: {n}"
      for ax in (← collectAxioms n) do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "unapproved axiom {ax} in {n}"
  let rules ← req.rules.mapM (inspectLink env mods (req.vendorModules.map String.toName))
  IO.println (Json.mkObj [
    ("lean_version", toJson Lean.versionString), ("modules", toJson req.modules),
    ("declarations_checked", toJson checked), ("module_counts", Json.mkObj counts.toList),
    ("partial_implementations", toJson partials), ("generated_ctor_indices", toJson ctorIndices),
    ("rules", Json.arr rules)]).compress

end FactoryNative
