import Trusted.MirAst

/- Value-only projection for the acyclic budget captures. Treat scalar moves
as reads, erase storage metadata, and encode bool/topology by 0 and 1.
No claim about ownership, layout, faults or Anneal's transition relation. -/
open Trusted.MirAst
namespace Projection

inductive E where
  | arg (i : Nat)
  | lit (n : Nat)
  | sub (a b : E)
  | wrap (a b : E)
  | add (a b : E)
  | mul (a b : E)
  | lo (a b : E)
  | hi (a b : E)
  | le (a b : E)
  | lt (a b : E)
  | branch (test zero nonzero : E)
  deriving Repr, DecidableEq

abbrev Regs := List (Nat × E)
def read (r : Regs) : Operand → Option E
  | .copy ⟨i, []⟩ | .move ⟨i, []⟩ => r.lookup i
  | .constant ⟨_, .scalar n⟩ => some (.lit n.toNat)
  | _ => none

def rhs (r : Regs) : Rvalue → Option E
  | .use x => read r x
  | .discriminant ⟨i, []⟩ => r.lookup i
  | .binaryOp op x y => do
    let a ← read r x
    let b ← read r y
    match op with
    | .sub => return .wrap a b
    | .le => return .le a b
    | .ge => return .le b a
    | .lt => return .lt a b
    | .gt => return .lt b a
    | _ => none
  | _ => none

def stmt (field : Nat) (r : Regs) : StatementKind → Option Regs
  | .nop | .storageLive _ | .storageDead _ => some r
  | .assign ⟨0, []⟩ (.aggregateStruct _ [a,b]) => do
    return (0, ← read r (if field = 0 then a else b)) :: r
  | .assign ⟨i, []⟩ x => do return (i, ← rhs r x) :: r
  | _ => none

def core (op : CoreCallOp) (a b : E) : Option E :=
  match op with
  | .numSaturatingSub .isize false => some (.sub a b)
  | .numSaturatingAdd .isize false => some (.add a b)
  | .numSaturatingMul .isize false => some (.mul a b)
  | .cmpMin .isize false => some (.lo a b)
  | .cmpMax .isize false => some (.hi a b)
  | _ => none

def inputs (n : Nat) : Regs := (List.range n).map fun i => (i+1, .arg i)

def walk (p : Program) (field : Nat) : Nat → Nat → Nat → Regs → Option E
  | 0, _, _, _ => none
  | fuel+1, fn, pc, regs => do
    let body ← p.bodies[fn]?
    let bb ← body.basicBlocks[pc]?
    let r ← bb.statements.foldlM (stmt field) regs
    match bb.terminator with
    | .return_ => r.lookup 0
    | .goto k => walk p field fuel fn k r
    | .switchInt x ⟨[(z,k)],j⟩ => do
      guard (z.toNat == 0)
      return .branch (← read r x) (← walk p field fuel fn k r) (← walk p field fuel fn j r)
    | .switchInt x ⟨[(z,k),(o,j)],_⟩ => do
      guard (z.toNat == 0 && o.toNat == 1)
      return .branch (← read r x) (← walk p field fuel fn k r) (← walk p field fuel fn j r)
    | .coreCall op [x,y] ⟨i,[]⟩ (some k) _ => do
      let v ← core op (← read r x) (← read r y)
      walk p field fuel fn k ((i,v)::r)
    | .call callee [x,y] ⟨i,[]⟩ (some k) _ => do
      let v ← walk p 0 fuel callee 0 [(1,← read r x),(2,← read r y)]
      walk p field fuel fn k ((i,v)::r)
    | _ => none

def project (p : Program) (field : Nat) : Option E := do
  let body ← p.bodies[p.entryDefId]?
  guard (field ≤ 1)
  walk p field 32 p.entryDefId 0 (inputs body.argumentCount)
end Projection

namespace Projection
abbrev top : Nat := 18446744073709551615
def flag (b : Bool) : Nat := if b then 1 else 0

def E.val (xs : List Nat) : E → Nat
  | .arg i => xs[i]?.getD 0
  | .lit n => n
  | .sub a b => a.val xs - b.val xs
  | .wrap a b => if b.val xs ≤ a.val xs then a.val xs - b.val xs
                 else top + 1 + a.val xs - b.val xs
  | .add a b => min top (a.val xs + b.val xs)
  | .mul a b => min top (a.val xs * b.val xs)
  | .lo a b => min (a.val xs) (b.val xs)
  | .hi a b => max (a.val xs) (b.val xs)
  | .le a b => if a.val xs ≤ b.val xs then 1 else 0
  | .lt a b => if a.val xs < b.val xs then 1 else 0
  | .branch t z n => if t.val xs = 0 then z.val xs else n.val xs

def value (p : Program) (xs : List Nat) (slot := 0) :=
  (project p slot).map (E.val xs)

open E
def room (a b : E) := branch (le b a) (lit 0) (wrap a b)
def sat (a b : E) := wrap (lit top) (room (wrap (lit top) a) b)

theorem room_val (xs : List Nat) (a b : E) :
    (room a b).val xs = a.val xs - b.val xs := by
  simp [room, E.val]
  (repeat' split) <;> omega

theorem sat_val (xs : List Nat) (a b : E) (h : a.val xs ≤ top) :
    (sat a b).val xs = min top (a.val xs + b.val xs) := by
  unfold sat
  rw [E.val, room_val]
  simp [E.val, h]
  (repeat' split) <;> omega

theorem sat_bound (xs : List Nat) (a b : E) : (sat a b).val xs ≤ top := by
  unfold sat
  rw [E.val, room_val]
  split <;> simp only [E.val] at * <;> omega

def unified (r s : E) (f : E → E → E) :=
  branch (le (arg 0) (arg 1))
    (branch (le s r) (f (arg 1) s) (f (arg 1) r))
    (branch (le s r) (f (arg 0) s) (f (arg 0) r))

def tandem (plus : E → E → E) :=
  branch (lt (plus (arg 2) (arg 4)) (arg 0)) (lit 0)
    (lt (plus (arg 3) (arg 5)) (arg 1))
end Projection
