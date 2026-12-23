namespace LayerCert

structure Formula where
  minimum : Nat
  layers : Nat
  price : Nat
  available : Nat

inductive Cert where
  | maximum (k : Nat)
  | unsat

def feasible (f : Formula) (n : Nat) : Prop :=
  f.minimum ≤ n ∧ n ≤ f.layers ∧ n * f.price ≤ f.available

def claim (f : Formula) : Cert → Prop
  | .maximum k => feasible f k ∧ ∀ n, feasible f n → n ≤ k
  | .unsat => ∀ n, ¬feasible f n

def checkCert (f : Formula) : Cert → Bool
  | .maximum k => decide (f.minimum ≤ k ∧ k ≤ f.layers ∧ k * f.price ≤ f.available ∧
      (k = f.layers ∨ f.available < (k+1) * f.price))
  | .unsat => decide (f.layers < f.minimum ∨ f.available < f.minimum * f.price)

theorem checkCert_sound (f : Formula) (c : Cert) (h : checkCert f c = true) :
    claim f c := by
  cases c with
  | maximum k =>
    simp only [checkCert, decide_eq_true_eq] at h
    obtain ⟨lo, hi, cost, bound⟩ := h
    refine ⟨⟨lo, hi, cost⟩, ?_⟩
    rintro n ⟨_, limit, paid⟩
    rcases bound with eq | over
    · exact eq.symm ▸ limit
    · apply Nat.le_of_not_lt
      intro lt
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ lt) paid) over
  | unsat =>
    simp only [checkCert, decide_eq_true_eq] at h
    rintro n ⟨lo, hi, cost⟩
    rcases h with empty | over
    · exact Nat.not_lt_of_ge (Nat.le_trans lo hi) empty
    · exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_right _ lo) cost) over

theorem exactFit : claim ⟨0, 24, 3, 21⟩ (.maximum 7) :=
  checkCert_sound _ _ (by decide)

theorem insufficient : claim ⟨8, 24, 3, 21⟩ .unsat :=
  checkCert_sound _ _ (by decide)

end LayerCert
