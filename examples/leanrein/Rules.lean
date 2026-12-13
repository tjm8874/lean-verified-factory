def budgetRule {W B : Type} (eq gt le : W → W → B) (sub : W → W → W)
    (branch : B → B → B → B) (no : B) (zero cap used req : W) :=
  branch (eq cap zero) (eq req zero)
    (branch (gt used cap) no (le req (sub cap used)))

def effectRule {B : Type} (both : B → B → B) (branch : B → B → B → B)
    (yes tainted external present approved nonempty hashOk sameRun : B) :=
  branch (both tainted external)
    (both (both (both (both present approved) nonempty) hashOk) sameRun) yes

def budget (c u r : Int64) := budgetRule (fun x y => decide (x = y))
  (fun x y => decide (x > y)) (fun x y => decide (x ≤ y)) (· - ·) cond false 0 c u r
def effect := effectRule (· && ·) cond true
