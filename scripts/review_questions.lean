
-- Appended only when generating a semantic review. Keep proof evidence out
-- of definition_closure.lean's specification-only digest.
-- Five field evaluations and the leading coefficient. Every triple
-- of columns covers all 125 triples, but four-way interactions can be missed.
private def jointValues (arity radix i : Nat) (orthogonal : Bool) : Array Nat :=
  if orthogonal then
    let a := i / 25
    let b := i / 5 % 5
    let c := i % 5
    let row := (Array.range 5).map fun t => (a + b*t + c*t*t) % 5
    (row.push c).extract 0 arity
  else
    (Array.range arity).reverse.map fun j => (i / radix^j) % radix

private def jointProbe (args : Array Expr) (body : Expr) (hi budget : Nat) : MetaM Json := do
  let mut vars := #[]
  let mut premises := #[]
  let mut unsupported := false
  for arg in args do
    let t ← Meta.inferType arg
    if t.isConstOf ``Nat then vars := vars.push arg
    else if ← Meta.isProp t then premises := premises.push t
    else unsupported := true
  let orthogonal := hi == 4 && budget == 125 && 4 ≤ vars.size && vars.size ≤ 6
  let result (status : String) (tried : Nat) (witness : Json := Json.null)
      (checks : Json := Json.null) :=
    Json.mkObj [("status", toJson status), ("tried", toJson tried), ("witness", witness),
      ("enumeration", toJson (if orthogonal then "oa_5_3" else "lexicographic")),
      ("premises", checks), ("range", toJson [0, hi]), ("budget", toJson budget), ("arity", toJson vars.size)]
  if premises.isEmpty || vars.isEmpty then return result "not_applicable" 0
  -- The reviewed theorem itself must establish False under these premises.
  if body.isConstOf ``False then return result "proved_contradiction" 0
  if unsupported then return result "undecidable" 0
  let radix := hi + 1
  let total := radix ^ vars.size
  for i in [:min budget total] do
    let values := jointValues vars.size radix i orthogonal
    let mut checks := #[]
    for premise in premises do
      let p := premise.replaceFVars vars (values.map mkNatLit)
      if p.hasFVar then return result "undecidable" (i+1)
      let b ← try Meta.whnf (← Meta.mkDecide p) catch _ => pure p
      if b.isConstOf ``Bool.false then checks := checks.push false
      else if !b.isConstOf ``Bool.true then return result "undecidable" (i+1)
      else checks := checks.push true
    if checks.all id then return result "found" (i+1) (toJson values) (toJson checks)
  return result (if budget < total then "budget_exhausted" else "not_found") (min budget total)

private def reviewGraph (hi budget : Nat) (mods : Array Name) (targets : Array (String × Name)) : MetaM Unit := do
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
    let (eq, probes, joint) ← Meta.forallTelescope decl.type fun args body => do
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
      return (eq, probes, ← jointProbe args body hi budget)
    IO.println ("REVIEW " ++ (Json.arr #[toJson label, toJson target.toString, toJson versionString,
      toJson (axioms.map Name.toString), Json.arr usage, eq, Json.arr probes, joint]).compress)
