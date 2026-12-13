import Rules

def op (s x y : String) := x ++ " " ++ s ++ " " ++ y

def main : IO Unit := do
  let output := remainingRule (op "<=") (op "-")
    (fun p a b => "if " ++ p ++ " { " ++ a ++ " } else { " ++ b ++ " }") "0" "x" "y"
  let test := fun (name sign : String) => "pub fn " ++ name ++ "(x:usize,y:usize)->bool { " ++
    fitsRule (op sign) "x" "y" ++ " }\n"
  IO.FS.writeFile "lib.rs" (test "strict" "<" ++ test "within" "<=" ++
    "pub fn room(x:usize,y:usize)->usize { " ++ output ++ " }\n")
  IO.FS.writeFile "generated.rs" (include_str "planner.rs.in")
