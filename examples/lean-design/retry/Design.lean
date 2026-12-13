namespace FactoryRules

-- R01
def canRetry (retried : Nat) (temporary : Bool) : Bool :=
  if temporary then
    if retried < 3 then true
    else false
  else false

end FactoryRules
