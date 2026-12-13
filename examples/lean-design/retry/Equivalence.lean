import Design
import Lean

namespace FactoryChecks

theorem equiv_R01 (retried : Nat) (temporary : Bool) :
    FactoryRules.canRetry retried temporary =
      (if temporary then
         if retried < 3 then true
         else false
       else false) := by
  first
  | rfl
  | cases temporary <;> by_cases ruleCase0 : retried < 3 <;> simp [FactoryRules.canRetry, *]

#eval show Lean.MetaM Unit from do
  IO.println ("AX equiv_R01 " ++ (Lean.toJson ((← Lean.collectAxioms ``equiv_R01).map (·.toString))).compress)

end FactoryChecks
