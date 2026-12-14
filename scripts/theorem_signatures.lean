import Lean
import Std.WP

open scoped Std.WP

/- Parse data with a fixed grammar. Do not elaborate a candidate, import its modules,
   or run its commands. A syntax extension we cannot parse is a hard error. -/
open Lean Parser

-- Projects using lemma as an alias get the same declaration grammar as theorem.
syntax (name := lockLemma) declModifiers "lemma " declId declSig declVal : command

-- Syntax only for the public go2lean forms used by LeanRein.
syntax "go_verify " "[" ident,* "]" : tactic
syntax "go_auto" : tactic
syntax "go_spec " ident : command

namespace FactoryLocks

-- Retain the exact bytes of tokens, including whitespace inside quoted literals.
-- A gap between tokens (including a comment) contributes one space.
private partial def leaves (s : Syntax) (out : Array Syntax := #[]) : Array Syntax :=
  match s with
  | .node _ _ args => args.foldl (fun acc arg => leaves arg acc) out
  | _ => out.push s

private def signature (id sig : Syntax) : IO String := do
  let mut value := ""
  let mut prev := none
  for token in leaves sig (leaves id[1]) do
    let some start := token.getPos? | throw (IO.userError "missing token position")
    let some stop := token.getTailPos? | throw (IO.userError "missing token end")
    if let some pos := prev then
      if start < pos then throw (IO.userError "overlapping signature tokens")
      if start > pos then value := value.push ' '
    match token with
    | .atom _ text => value := value ++ text
    | .ident _ raw .. => value := value ++ raw.toString
    | _ => throw (IO.userError "invalid signature token")
    prev := some stop
  return value

-- Only an expression to the right of := is an edit candidate. The declaration,
-- any typed have binder, trailing where clause and surrounding tactics stay fixed.
private partial def haveBodies (s : Syntax) (rows : Array Json := #[]) : Array Json := Id.run do
  let mut acc := rows
  if s.isOfKind `Lean.Parser.Tactic.tacticHave__ then
    let decl := s[2][0]
    if decl.isOfKind `Lean.Parser.Term.letIdDecl && decl[3].isAtom &&
        decl[3].getAtomVal == ":=" && !decl[2].getArgs.isEmpty then
      if let (some a, some b) := (decl[4].getPos?, decl[4].getTailPos?) then
        acc := acc.push (Json.mkObj [("start", toJson a.byteIdx), ("end", toJson b.byteIdx)])
  return s.getArgs.foldl (fun prev child => haveBodies child prev) acc

private def editBody (body : Syntax) : Json := Id.run do
  if body.isOfKind `Lean.Parser.Command.declValSimple && body[0].getAtomVal == ":=" then
    if let (some a, some b) := (body[1].getPos?, body[1].getTailPos?) then
      return Json.mkObj [("start", toJson a.byteIdx), ("end", toJson b.byteIdx),
        ("haves", Json.arr (haveBodies body[1]))]
  return Json.null

private def entry (file : String) (id sig body : Syntax) : IO Json := do
  unless id.isOfKind `Lean.Parser.Command.declId && id[0].isIdent &&
      sig.isOfKind `Lean.Parser.Command.declSig && !sig.hasMissing &&
      (body.isOfKind `Lean.Parser.Command.declValSimple ||
       body.isOfKind `Lean.Parser.Command.declValEqns ||
       body.isOfKind `Lean.Parser.Command.whereStructInst) && !body.hasMissing do
    throw (IO.userError s!"{file}: incomplete theorem declaration")
  let some stop := sig.getTailPos? | throw (IO.userError s!"{file}: unknown proposition end")
  let some start := body.getPos? | throw (IO.userError s!"{file}: unknown proof start")
  let some finish := body.getTailPos? | throw (IO.userError s!"{file}: unknown proof end")
  unless stop ≤ start do throw (IO.userError s!"{file}: overlapping proof and proposition")
  return Json.mkObj [("name", toJson id[0].getId.toString),
    ("signature", toJson (← signature id sig)),
    ("proof_start", toJson start.byteIdx), ("edit", editBody body),
    ("proof_end", toJson finish.byteIdx)]

private partial def collect (file : String) (cmd : Syntax) (rows : Array Json) : IO (Array Json) := do
  if cmd.isOfKind `lockLemma then
    return rows.push (← entry file cmd[2] cmd[3] cmd[4])
  if cmd.isOfKind `Lean.Parser.Command.declaration && cmd[1].isOfKind `Lean.Parser.Command.theorem then
    let decl := cmd[1]
    return rows.push (← entry file decl[1] decl[2] decl[3])
  if cmd.isOfKind `Lean.Parser.Command.mutual || cmd.isOfKind `Lean.Parser.Command.in ||
      cmd.isOfKind `null then
    return ← cmd.getArgs.foldlM (fun acc child => collect file child acc) rows
  -- Reject unhandled wrappers rather than silently omitting a declaration.
  if (cmd.find? fun t => t.isOfKind `Lean.Parser.Command.theorem || t.isOfKind `lockLemma).isSome then
    throw (IO.userError s!"{file}: unsupported theorem context")
  return rows

private def scan (env : Environment) (file input : String) : IO Json := do
  let ctx := mkInputContext input file
  let (_, initial, msgs) ← parseHeader ctx
  let mut state := initial
  let mut rows := #[]
  if msgs.hasErrors then throw (IO.userError s!"{file}: invalid header")
  repeat
    let (cmd, next, log) := parseCommand ctx { env, options := {} } state {}
    if log.hasErrors || next.recovering then
      let p := ctx.fileMap.toPosition state.pos
      throw (IO.userError s!"{file}:{p.line}:{p.column}: Lean could not parse command")
    if cmd.isOfKind `Lean.Parser.Command.eoi then break
    if isTerminalCommand cmd || next.pos ≤ state.pos then
      throw (IO.userError s!"{file}: incomplete parse")
    rows ← collect file cmd rows
    state := next
  return Json.mkObj [("file", toJson file), ("declarations", toJson rows)]

#eval show CoreM Unit from do
  unless Lean.versionString == "4.36.0" do throwError "requires Lean 4.36.0"
  let some path ← IO.getEnv "FACTORY_LOCK_INPUT" | throwError "missing input"
  let raw ← IO.FS.readFile path
  let .ok files := Json.parse raw >>= (fromJson? (α := Array (String × String)))
    | throwError "invalid input"
  let env ← getEnv
  let result ← files.mapM fun (file, input) => scan env file input
  IO.println (toJson result).compress

end FactoryLocks
