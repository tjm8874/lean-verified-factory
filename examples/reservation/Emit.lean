import Model

def op (symbol x y : String) := "(" ++ x ++ " " ++ symbol ++ " " ++ y ++ ")"

def render (rust : Bool) : String :=
  let condExpr := acceptRule (op "==") (op "<") (op "<=")
    (op (if rust then "&" else "&&")) (op (if rust then "|" else "||"))
    ("!" ++ ·) "0" "1" "s" "x" "y" "a" "c"
  let branch := fun (b x y : String) =>
    if rust then "if " ++ b ++ " { " ++ x ++ " } else { " ++ y ++ " }"
    else "if " ++ b ++ " { return " ++ x ++ " }; return " ++ y
  let next := advanceRule branch (op "+") "1" "s" "ok"
  let left := balanceRule branch (op "-") "x" "y" "charge"
  if rust then
    "pub fn accept(s:u32,x:u32,y:u32,a:bool,c:bool)->bool { " ++ condExpr ++ " }\n" ++
    "pub fn advance(s:u32,ok:bool)->u32 { " ++ next ++ " }\n" ++
    "pub fn balance(x:u32,y:u32,charge:bool)->u32 { " ++ left ++ " }\n"
  else
    "package policy\nfunc Accept(s,x,y uint32,a,c bool) bool { return " ++ condExpr ++ " }\n" ++
    "func Advance(s uint32,ok bool) uint32 { " ++ next ++ " }\n" ++
    "func Balance(x,y uint32,charge bool) uint32 { " ++ left ++ " }\n"

-- The host adapters share the same ordered scalar fields.
def fields (rust : Bool) (name : String) (xs : List (String × Bool)) : String :=
  let member := fun (field, flag) =>
    if rust then field ++ (if flag then ":bool" else ":u32")
    else field.capitalize ++ (if flag then " bool" else " uint32")
  (if rust then "struct " ++ name else "type " ++ name ++ " struct") ++ " { " ++
    String.intercalate (if rust then ", " else "; ") (xs.map member) ++ " }\n"

def types (rust : Bool) :=
  fields rust "Input" [("state",false),("requested",false),("remaining",false),
    ("auth",true),("commit",true)] ++
  fields rust "Output" [("accepted",true),("state",false),("remaining",false)]

def main : IO Unit := do
  for rust in [false,true] do
    let path := if rust then "main.rs" else "main.go"
    let adapter ← IO.FS.readFile (path ++ ".in")
    IO.FS.writeFile path (adapter ++ "\n" ++ types rust)
  IO.FS.writeFile "policy/policy_gen.go" (render false)
  IO.FS.writeFile "lib.rs" (render true)
  for s in ([0,1,2,3,4294967295] : List UInt32) do
    for c in [false,true] do
      for a in [false,true] do
        for x in ([0,1,2,3,2147483647,2147483648,4294967294,4294967295] : List UInt32) do
          for y in ([0,1,2,3,2147483647,2147483648,4294967294,4294967295] : List UInt32) do
            let o := step ⟨s,x,y,a,c⟩
            IO.println s!"{s} {x} {y} {a} {c} {o.accepted} {o.state} {o.remaining}"
