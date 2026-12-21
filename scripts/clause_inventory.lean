import Lean

/- Run only on reviewed Lake projects after building the requested modules.
   Preserve argument order and tree shape, omitting proofs and decision instances. -/
namespace ClauseAudit
open Lean Meta

-- Compare the partially applied operator before dropping its instance. Checking
-- only sampled applications could miss differences outside the probe range.
private def standardNat (actual canonical : Expr) : MetaM Unit := do
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) actual canonical
    | throwError "nonstandard Nat operation or literal: {actual}"

private partial def tree (x raw : Expr) : MetaM Json := do
  let e := raw.consumeMData
  if e == x then return "$0"
  if e.isConstOf `Bool.true then return toJson true
  if e.isConstOf `Bool.false then return toJson false
  let args := e.getAppArgs
  let head := e.getAppFn.constName?.getD .anonymous
  if head == `Decidable.decide then return ← tree x args[0]!
  if head == `OfNat.ofNat && args[0]!.isConstOf `Nat then
    if let .lit (.natVal n) := args[1]! then
      standardNat e (mkRawNatLit n)
      return toJson n
  if head == `Option.none then return Json.null
  if head == `Option.some then
    if let .lit (.strVal s) := args.back! then return .arr #["some", toJson s]
  if head == `ite then
    return .arr #["if", ← tree x args[1]!, ← tree x args[3]!, ← tree x args[4]!]
  if head == `Not || head == `Bool.not then return .arr #["not", ← tree x args.back!]
  let operators : List (Name × String) := [
    (`LT.lt, "lt"), (`LE.le, "le"), (`Eq, "eq"), (`Ne, "ne"),
    (`BEq.beq, "eq"), (`bne, "ne"), (`HAdd.hAdd, "add"),
    (`And, "and"), (`Or, "or"), (`Bool.and, "and"), (`Bool.or, "or")]
  if let some op := operators.lookup head then
    let a := args[args.size - 2]!
    let b := args.back!
    unless op == "and" || op == "or" do
      unless (← inferType a).isConstOf `Nat && (← inferType b).isConstOf `Nat do
        throwError "expected Nat operands"
      let fn := e.appFn!.appFn!
      if head == `LT.lt then standardNat fn (mkConst `Nat.lt)
      if head == `LE.le then standardNat fn (mkConst `Nat.le)
      if head == `HAdd.hAdd then standardNat fn (mkConst `Nat.add)
      if head == `BEq.beq || head == `bne then
        let eq := mkApp2 (mkConst `BEq.beq [.zero]) (mkConst `Nat) args[1]!
        standardNat eq (mkConst `Nat.beq)
    return .arr #[toJson op, ← tree x a, ← tree x b]
  throwError "unsupported expression: {e}"

def extract (mod name : Name) : MetaM Unit := do
  unless Lean.versionString == "4.36.0" do throwError "requires Lean 4.36.0"
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
  unless env.header.moduleData[idx.toNat]!.constNames.contains name do
    throwError "wrong module for {name}"
  let info ← getConstInfo name
  let row ← match info with
    | .defnInfo d => lambdaTelescope d.value fun xs e => do
      unless xs.size == 1 && (← inferType xs[0]!).isConstOf `Nat do
        throwError "expected one Nat parameter"
      let ty ← inferType e
      unless ty.isConstOf `Bool || ty == mkApp (mkConst `Option [.zero]) (mkConst `String) do
        throwError "expected Bool or Option String"
      pure (Json.arr #["definition", .arr #[], ← tree xs[0]! e])
    | .thmInfo t => forallTelescope t.type fun xs e => do
      unless !xs.isEmpty && (← inferType xs[0]!).isConstOf `Nat do
        throwError "expected a Nat parameter"
      let guards ← (xs.extract 1 xs.size).mapM fun g => do
        let ty ← inferType g
        unless ← isProp ty do throwError "expected a guard"
        tree xs[0]! ty
      pure (Json.arr #["theorem", .arr guards, ← tree xs[0]! e])
    | _ => throwError "unsupported declaration {name}"
  IO.println (Json.arr #[toJson name.toString, row]).compress

end ClauseAudit

/- Parse diagnostic goals as data in a clean environment, never elaborate a log or
   import a failing project. Only match the single Nat variable from the context. -/
namespace ClauseAudit
open Lean

private partial def shape (x : Name) (term : Syntax) : Option Json := do
  match term with
  | `(($e)) => shape x e
  | `($n:num) => return toJson n.getNat
  | `($v:ident) => guard (v.getId == x); return "$0"
  | `($a + $b) => return .arr #["add", ← shape x a, ← shape x b]
  | `($a < $b) => return .arr #["lt", ← shape x a, ← shape x b]
  | `($a ≤ $b) => return .arr #["le", ← shape x a, ← shape x b]
  | `($a = $b) => return .arr #["eq", ← shape x a, ← shape x b]
  | `($a ≠ $b) => return .arr #["ne", ← shape x a, ← shape x b]
  | `($a ∧ $b) => return .arr #["and", ← shape x a, ← shape x b]
  | `($a ∨ $b) => return .arr #["or", ← shape x a, ← shape x b]
  | `(¬ $a) => return .arr #["not", ← shape x a]
  | _ => none

def goals : CoreM Unit := do
  unless Lean.versionString == "4.36.0" do throwError "requires Lean 4.36.0"
  let some path ← IO.getEnv "FACTORY_GOAL_INPUT" | throwError "missing input"
  let raw ← IO.FS.readFile path
  let .ok rows := Json.parse raw >>= (fromJson? (α := Array (String × String)))
    | throwError "invalid input"
  let env ← getEnv
  let shapes := rows.map fun (x, text) =>
    (Parser.runParserCategory env `term text).toOption.bind (shape x.toName)
  IO.println (toJson shapes).compress

end ClauseAudit
