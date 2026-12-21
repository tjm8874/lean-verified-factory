
-- Appended only when generating a semantic review. Keep proof evidence out
-- of definition_closure.lean's specification-only digest.
private def reviewGraph (mods : Array Name) (targets : Array (String × Name)) : MetaM Unit := do
  lockGraph mods targets
  let env ← getEnv
  for (label, mod) in targets do
    let target ← resolveTarget env mod label
    let some (.thmInfo decl) := env.find? target | throwError "expected theorem"
    let axioms ← collectAxioms target
    let usage ← Meta.lambdaTelescope decl.value fun args body =>
      args.mapM fun arg => do
        let isHyp ← Meta.isProp (← Meta.inferType arg)
        pure (if isHyp then toJson (body.containsFVar arg.fvarId!) else Json.null)
    let (eq, probes) ← Meta.forallTelescope decl.type fun args body => do
      let eq ← match body.eq? with
        | some (_, lhs, rhs) => pure (toJson (← Meta.isDefEq lhs rhs))
        | none => pure Json.null
      let mut probes := #[]
      -- Try all small uniform Nat assignments, leaving non-decidable
      -- hypotheses unknown. This is evidence about one premise at a time.
      for arg in args do
        let t ← Meta.inferType arg
        if !(← Meta.isProp t) then continue
        let mut answers := #[]
        for n in [:5] do
          let mut p := t
          for v in args do
            if (← Meta.inferType v).isConstOf ``Nat then p := p.replaceFVar v (mkNatLit n)
          let ans ← try
            let b ← Meta.whnf (← Meta.mkDecide p)
            pure (if b.isConstOf ``Bool.true then toJson true else
              if b.isConstOf ``Bool.false then toJson false else Json.null)
          catch _ => pure Json.null
          answers := answers.push ans
        probes := probes.push (Json.arr answers)
      return (eq, probes)
    IO.println ("REVIEW " ++ (Json.arr #[toJson label, toJson target.toString, toJson versionString,
      toJson (axioms.map Name.toString), Json.arr usage, eq, Json.arr probes]).compress)
