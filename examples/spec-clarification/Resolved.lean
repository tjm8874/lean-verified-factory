-- Clarification basis SHA-256 6b316687b71c59db8558b9df7a3ab3b8848f0c58255f789898807ad371a86148
import Candidates

namespace Resolved

def limit (n : Nat) : Option String :=
  if n ≤ 1000000 then Candidates.limitA n else none

def zero (n : Nat) : Option String :=
  if n ≤ 16 then Candidates.zeroB n else none

def retry (n : Nat) : Option String :=
  if n ≤ 10 then Candidates.retryA n else none

end Resolved
