import Rules

namespace Roundtrip

inductive Target where
  | go
  | rust

-- Distinct types prevent using an emitted predicate in an arithmetic expression.
structure Word where
  code : String

structure Test where
  code : String

def plus (x y : Word) : Word := ⟨s!"({x.code} + {y.code})"⟩
def le (x y : Word) : Test := ⟨s!"({x.code} <= {y.code})"⟩

-- Strip the outer grouping only at a function return.
def body (code : String) : String := ((code.drop 1).dropEnd 1).toString

def render (target : Target) : String :=
  let x : Word := ⟨"x"⟩
  let y : Word := ⟨"y"⟩
  let total := (sumRule plus x y).code
  let fits := (fitsRule le x y).code
  let left := remainingRule le (fun a b => ⟨s!"{a.code} - {b.code}"⟩)
    (fun c t e => Word.mk (match target with
      | .go => "if " ++ body c.code ++ " { return " ++ t.code ++ " }; return " ++ e.code
      | .rust => "if " ++ body c.code ++ " { " ++ t.code ++ " } else { " ++ e.code ++ " }"))
    ⟨"0"⟩ x y
  match target with
  | .go =>
    -- go2lean annotations use mathematical integers, including in the overflow case.
    "package policy\n\n" ++
    "//lean:ensures result == x + y || result == x - (4294967295 - y) - 1\n" ++
    "func Add(x, y uint32) uint32 { return " ++ body total ++ " }\n\n" ++
    "//lean:ensures result == (x <= y)\n" ++
    "func Fits(x, y uint32) bool { return " ++ body fits ++ " }\n" ++
    "func Remaining(x, y uint32) uint32 { " ++ left.code ++ " }\n"
  | .rust =>
    -- This fixture intentionally targets -C overflow-checks=no.
    "pub fn add(x: u32, y: u32) -> u32 { " ++ body total ++ " }\n" ++
    "pub fn fits(x: u32, y: u32) -> bool { " ++ body fits ++ " }\n" ++
    "pub fn remaining(x: u32, y: u32) -> u32 { " ++ left.code ++ " }\n"

def vectors : List UInt32 :=
  [0, 1, 2, 65535, 65536, 2147483647, 2147483648, 4294967294, 4294967295]

end Roundtrip

open Roundtrip

def main : IO Unit := do
  IO.FS.writeFile "policy/policy_gen.go" (render .go)
  IO.FS.writeFile "lib.rs" (render .rust)
  for x in vectors do
    for y in vectors do
      let total := sumRule (· + ·) x y
      let fits := fitsRule (fun a b => decide (a ≤ b)) x y
      let left := remainingRule (fun a b => decide (a ≤ b)) (· - ·) cond 0 x y
      IO.println s!"{x} {y} {total} {fits} {left}"
