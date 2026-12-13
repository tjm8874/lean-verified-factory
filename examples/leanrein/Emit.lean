import Rules

def op (symbol x y : String) := "(" ++ x ++ " " ++ symbol ++ " " ++ y ++ ")"
def branch (c t e : String) := "if " ++ c ++ " { return " ++ t ++ " }; " ++
  (if e.startsWith "if " then e else "return " ++ e)

def main : IO Unit := do
  let b := budgetRule (op "==") (op ">") (op "<=") (op "-") branch
    "false" "0" "cap" "used" "req"
  let a := effectRule (op "&&") branch "true" "t" "e" "p" "s" "n" "h" "r"
  IO.FS.writeFile "policy/policy.go" ("package policy\n" ++
    "func Budget(cap,used,req int) bool { " ++ b ++ " }\n" ++
    "func Effect(t,e,p,s,n,h,r bool) bool { " ++ a ++ " }\n")
  let m := Int64.maxValue
  let amounts : List Int64 := [0,1,2,3,40,60,61,100,101,m-1,m]
  for c in amounts do
    for u in amounts do
      for r in amounts do
        IO.println s!"B {c} {u} {r} {budget c u r}"
  for mask in [:128] do
    let bit := fun (i : Nat) => mask.testBit i
    IO.println s!"A {mask} {effect (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) (bit 5) (bit 6)}"
