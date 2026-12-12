/- Pure source shared with the isolated Anneal specification module.
   Instantiate the operators with either values or source constructors. -/
def sumRule {W : Type} (plus : W → W → W) (x y : W) : W :=
  plus x y

def fitsRule {W B : Type} (le : W → W → B) (needed available : W) : B :=
  le needed available
