-- State codes are 0 (open), 1 (reserved), 2 (closed). Other codes cannot pass.
def acceptRule {W B : Type} (eq lt le : W → W → B) (both either : B → B → B)
    (neg : B → B) (zero one state requested remaining : W) (auth commit : B) : B :=
  either (both (both (both (both (eq state zero) (neg commit)) auth)
    (lt zero requested)) (le requested remaining)) (both (eq state one) commit)

def advanceRule {W B : Type} (branch : B → W → W → W) (plus : W → W → W)
    (one state : W) (accepted : B) := branch accepted (plus state one) state

def balanceRule {W B : Type} (branch : B → W → W → W) (sub : W → W → W)
    (requested remaining : W) (charge : B) := branch charge (sub remaining requested) remaining
