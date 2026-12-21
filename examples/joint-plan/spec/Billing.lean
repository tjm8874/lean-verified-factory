namespace Billing

def reserve (units : Nat) : Nat := units + 1

def settle (units : Nat) : Nat := reserve (reserve units)

theorem advance (n : Nat) : n < n + 1 := Nat.lt_succ_self n

theorem reserveValid (n : Nat) : n < reserve n := advance n

theorem ordered (n : Nat) : reserve n < settle n := reserveValid (reserve n)

theorem settleValid (n : Nat) : n < settle n :=
  Nat.lt_trans (reserveValid n) (ordered n)

end Billing
