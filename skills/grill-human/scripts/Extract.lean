/- Inspect imported, elaborated expressions. Only the requested module is read. -/
import Lean
import Design

open Lean Meta

private def arr (xs : List Json) := Json.arr xs.toArray
private def term (n : String) (xs : List Json) := arr (toJson n :: xs)

private partial def encode (e : Expr) : Json :=
  match e.consumeMData with
  | .lam n t b _     => term "lambda" [toJson n.toString, encode t, encode b]
  | .forallE n t b _ => term "forall" [toJson n.toString, encode t, encode b]
  | .bvar k          => term "var" [toJson k]
  | .const n _       => term n.toString []
  | .lit (.natVal k) => term "num" [toJson k]
  | .app .. =>
      let a := e.consumeMData
      if let .const n _ := a.getAppFn.consumeMData then
        term n.toString (a.getAppArgs.toList.map encode)
      else term "unsupported" [toJson "non-constant function"]
  | _ => term "unsupported" [toJson "expression outside profile"]

#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Design | throwError "missing input module"
  for ci in env.header.moduleData[idx.toNat]!.constants do
    unless ci.name.getPrefix == `__SPEC_NAMESPACE__ do continue
    let some pos ← findDeclarationRanges? ci.name | continue
    let kind := match ci with
      | .defnInfo _ => "def"
      | .thmInfo _ => "theorem"
      | _ => "other"
    let expr := match ci with
      | .defnInfo d => d.value
      | _ => ci.type
    let ax ← collectAxioms ci.name
    let entry := Json.mkObj [
      ("name", toJson ci.name.toString), ("kind", toJson kind),
      ("start", toJson pos.selectionRange.pos.line), ("end", toJson pos.range.endPos.line),
      ("type", toJson (toString (← ppExpr ci.type))),
      ("axioms", toJson (ax.map (·.toString))),
      ("expr", encode expr) ]
    IO.println ("DOC1 " ++ entry.compress)
