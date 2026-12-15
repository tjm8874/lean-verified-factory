-- Finite fixture only. Descending timestamps, ascending numeric identifiers.
def afterCursor (stamp id prevStamp prevId : Nat) : Bool :=
  decide (stamp < prevStamp ∨ (stamp = prevStamp ∧ id > prevId))

theorem tie (t i : Nat) : afterCursor t (i+1) t i = true := by
  simp [afterCursor]

theorem noRepeat (t i : Nat) : afterCursor t i t i = false := by
  simp [afterCursor]

def main : IO Unit := do
  for stamp in [99,100,101] do
    for id in [0,1,2] do
      IO.println s!"{stamp} {id} {afterCursor stamp id 100 1}"
