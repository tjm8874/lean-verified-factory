namespace Candidates

def limitA (used : Nat) : Option String :=
  some (if used ≤ 10 then "allow" else "deny")

def limitB (used : Nat) : Option String :=
  some (if used < 10 then "allow" else "deny")

def zeroA (slots : Nat) : Option String :=
  if slots == 0 then none else some "ready"

def zeroB (slots : Nat) : Option String :=
  some (if slots == 0 then "wait" else "ready")

def retryA (n : Nat) : Option String :=
  some (if n ≤ 2 then "retry" else "stop")

def retryB (n : Nat) : Option String :=
  some (if n < 3 then "retry" else "stop")

end Candidates
