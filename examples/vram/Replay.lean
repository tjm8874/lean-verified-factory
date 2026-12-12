import LeanSonic.Proofs.VramAdmissionRefinement
open LeanSonic.Proofs.VramAdmission LeanSonic.Generated.VramAdmissionRustModel
open LeanSonic.Proofs.VramAdmissionRefinement

theorem satByRoom (limit a b : Nat) :
    limit - (limit - a - b) = min limit (a + b) := by omega

def cap (a b : Nat) := min (2^64 - 1) (a + b)

def budget (v h x y r s : Nat) (u : Bool) : Nat × Nat × Bool :=
  if u then
    let pool := min v h
    let reserve := max r s
    (pool - reserve, pool - reserve, decide (pool > cap (cap x y) reserve))
  else (v-r, h-s, decide (v > cap x r ∧ h > cap y s))

def tag : KvMode → Nat
  | .denseFp16 => 0
  | .denseInt8 => 1
  | .denseNvfp4 => 2
  | .basinKv => 3

def replay : List Nat → String
  | [0,v,h,x,y,r,s,u] =>
    let (b,c,t) := budget v h x y r s (u == 1)
    s!"B {b} {c} {t}"
  | [1,v,f,l,p,h,q,a,b,c,d,s,r,i,ctx,n,m] =>
    let fp : ModelFootprint := ⟨f,l,p,h,q,a,b,c,d,s,r,i == 1⟩
    let mode : KvMode := #[.denseFp16,.denseInt8,.denseNvfp4,.basinKv][m]?.getD .denseFp16
    match rustSolveVramPlan v fp ctx n mode with
    | .admitted z =>
      let t := if z.unembedTier == .vram then 0 else 1
      s!"A {z.residentLayers} {z.spilledLayers} {t} {tag z.kvMode} {z.totalUsedBytes}"
    | .rejected x y => s!"R {x} {y}"
    | .unsupportedKvMode o => s!"U {tag o}"
  | _ => "invalid"

def main (args : List String) : IO Unit := do
  for row in (← IO.FS.readFile args.head!).trimAscii.toString.splitOn "\n" do
    IO.println (replay ((row.splitOn " ").map String.toNat!))
