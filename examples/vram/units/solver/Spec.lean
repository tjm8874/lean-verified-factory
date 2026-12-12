prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
structure Input where
  free : Nat
  fixed : Nat
  layers : Nat
  price : Nat
  head : Nat
  proxy : Nat
  fp : Nat
  int8 : Nat
  nv : Nat
  basin : Nat
  scratch : Nat
  reserve : Nat
  flist : Bool
  ctx : Nat
  seq : Nat
  mode : Nat

def sat (n : Nat) := min 18446744073709551615 n
def rate (x : Input) :=
  if x.mode = 0 then x.fp else if x.mode = 1 then x.int8 else
  if x.mode = 2 then x.nv else x.basin
def unsupported (x : Input) : Prop :=
  rate x = 0 ∧ (x.mode = 3 ∨ (x.ctx ≠ 0 ∧ x.seq ≠ 0))
def units (x : Input) := if x.mode = 3 then x.seq else sat (x.ctx * x.seq)
def base (x : Input) :=
  sat (sat (x.fixed + sat (units x * rate x)) + sat (x.scratch + x.reserve))
def full (x : Input) := sat (sat (base x + x.head) + sat (x.layers * x.price))
def host (x : Input) := !x.flist && decide (x.proxy < x.head)
def floorBytes (x : Input) := sat (base x + if host x then x.proxy else x.head)
def count (x : Input) :=
  if x.price = 0 then x.layers else min x.layers ((x.free - floorBytes x) / x.price)
def val (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
def admitted (k spill tier mode total : Nat) : Val :=
  .adtVal 0 (.tuple [val k, val spill, val tier, val mode, val total])
def solve (x : Input) : Val :=
  if rate x = 0 ∧ (x.mode = 3 ∨ (x.ctx ≠ 0 ∧ x.seq ≠ 0)) then
    .adtVal 2 (.tuple [val x.mode])
  else if full x ≤ x.free then admitted x.layers 0 0 x.mode (full x)
  else if x.free < floorBytes x then .adtVal 1 (.tuple [val (floorBytes x), val x.free])
  else admitted (count x) (x.layers - count x) (if host x then 1 else 0) x.mode
    (sat (floorBytes x + sat (count x * x.price)))
def goal (p : Program) (q : Query) : Prop :=
  match q.args with
  | [.scalar v,.scalar f,.scalar l,.scalar b,.scalar u,.scalar r,
     .scalar fp,.scalar i,.scalar n,.scalar z,.scalar s,.scalar a,
     .bool flag,.scalar c,.scalar t,.scalar m] =>
    let x : Input := ⟨v.bits.toNat,f.bits.toNat,l.bits.toNat,b.bits.toNat,u.bits.toNat,
      r.bits.toNat,fp.bits.toNat,i.bits.toNat,n.bits.toNat,z.bits.toNat,s.bits.toNat,
      a.bits.toNat,flag,c.bits.toNat,t.bits.toNat,m.bits.toNat⟩
    BehaviorV2 (entryProgForBody p 0) q (.returned ⟨solve x,q.callerMem⟩)
  | _ => False
def specs : SpecsV2 := ⟨fun _ _ => True, fun p =>
  ∃ body, Trusted.MirSemantics.getElem? p.bodies 0 = some body ∧
  ∀ q : Query, ValidEntryArgsV2 body q → goal p q⟩
end Spec
