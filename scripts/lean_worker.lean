import Lean

-- Trusted scratch projects only. Import environments live for one batch.
-- Discard every command state before the next candidate, including messages.
open Lean Elab

unsafe def main (args : List String) : IO Unit := do
  let [source, output] := args | throw (IO.userError "missing worker files")
  initSearchPath (← findSysroot)
  let .ok raw := Json.parse (← IO.FS.readFile source) | throw (IO.userError "bad input")
  let .ok texts := fromJson? (α := Array String) raw | throw (IO.userError "bad sources")
  let opts := Options.empty.setBool `Elab.async false
  let mut cache : List (String × Environment) := []
  let mut hits := 0
  let mut results := #[]
  for text in texts do
    let input := Parser.mkInputContext text "<stdin>"
    let (header, ps, log) ← Parser.parseHeader input
    if log.hasErrors then throw (IO.userError "invalid header")
    let key := String.Pos.Raw.extract text 0 ps.pos
    let env ← match cache.lookup key with
      | some saved => do
        hits := hits + 1
        pure saved
      | none => do
        enableInitializersExecution
        let (env, msgs) ← processHeader header opts log input
        if msgs.hasErrors then
          for m in msgs.toList do IO.eprintln (← m.toString)
          throw (IO.userError "import failed")
        pure env
    cache := (key, env) :: (cache.filter fun pair => pair.1 != key).take 3
    let result ← IO.processCommands input ps (Command.mkState env {} opts)
    results := results.push (!result.commandState.messages.hasErrors)
  IO.FS.writeFile output (toJson (results, hits)).compress
