import Lean

/-! Measure one declaration at a time. The module's own parser and scopes are
    preserved so that local notation and comments do not require source edits. -/
open Lean Elab Frontend

private partial def tokens (stx : Syntax) : Nat :=
  if stx.isAtom || stx.isIdent then 1
  else stx.getArgs.foldl (fun n s => n + tokens s) 0

private def measureCommands : FrontendM Unit := do
  repeat
    updateCmdPos
    let st ← getCommandState
    let scope := st.scopes.head!
    if scope.opts.getBool `Elab.async false then throw (IO.userError "async elaboration")
    let (cmd, ps, log) := Parser.parseCommand (← getInputContext)
      {env := st.env, options := scope.opts, currNamespace := scope.currNamespace,
       openDecls := scope.openDecls} (← getParserState) st.messages
    setParserState ps
    setMessages log
    let start ← IO.getNumHeartbeats
    elabCommandAtFrontend cmd
    let elapsed := (← IO.getNumHeartbeats) - start
    if (← getCommandState).messages.hasErrors then
      for msg in (← getCommandState).messages.toList do
        if msg.severity == .error then IO.eprintln (← msg.toString)
      throw (IO.userError "command replay failed")
    if Parser.isTerminalCommand cmd then break
    if cmd.isOfKind `Lean.Parser.Command.declaration &&
       cmd[1].isOfKind `Lean.Parser.Command.theorem then
      let decl := cmd[1]
      let body := decl[3]
      let name := decl[1][0].getId
      let env := (← getCommandState).env
      let some pos := decl[1][0].getPos? | throw (IO.userError "missing name position")
      let position := (← getInputContext).fileMap.toPosition pos
      let mut matchesAtName := #[]
      for (n, info) in env.constants.map₂ do
        if info.isTheorem && !st.env.contains n then
          if let some ranges := declRangeExt.find? env n then
            if ranges.selectionRange.pos == position then
              matchesAtName := matchesAtName.push n
      let #[qualified] := matchesAtName | throw (IO.userError s!"ambiguous theorem {name}")
      let some a := body.getPos? | throw (IO.userError "no proof position")
      let some b := body.getTailPos? | throw (IO.userError "no proof end")
      IO.println ("COST " ++ (Json.arr #[toJson name.toString, toJson qualified.toString, toJson (tokens body),
        toJson elapsed, toJson a.byteIdx, toJson b.byteIdx]).compress)
    else if (cmd.find? (·.isOfKind `Lean.Parser.Command.theorem)).isSome then
      throw (IO.userError "unsupported theorem wrapper")

unsafe def main (args : List String) : IO Unit := do
  let [file, mod] := args | throw (IO.userError "expected source file and module")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, ps, log) ← Parser.parseHeader input
  let opts := Options.empty.setBool `Elab.async false
  let (env, msgs) ← processHeader header opts log input (mainModule := mod.toName)
  let state : Frontend.State := { parserState := ps, cmdPos := ps.pos, commandState := Command.mkState (env.setMainModule mod.toName) msgs opts }
  let _ ← (measureCommands.run {inputCtx := input}).run state
  IO.println "COST_DONE"
