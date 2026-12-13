import Trusted.MirSemantics.CoreContracts
open Trusted.MirAst Trusted.MirSemantics
namespace Word64

abbrev limit : Nat := 18446744073709551615
def word (n : Nat) : ScalarVal := ⟨.isize, false, BitVec.ofNat 128 n⟩

theorem trunc (n : Nat) (h : n < 2^128) :
    truncateBits .isize (BitVec.ofNat 128 n) = BitVec.ofNat 128 (n % 2^64) := by
  change BitVec.ofNat 128 (BitVec.ofNat 64 ((BitVec.ofNat 128 n).toNat >>> 0)).toNat = _
  simp [Nat.mod_eq_of_lt h]

theorem sat (z : Int) :
    saturateScalar .isize false z = .ok (word (min limit z.toNat)) := by
  unfold saturateScalar truncateScalarWithHostOverflow truncateScalar intHostOverflow
  cases z with
  | negSucc n => simp; rfl
  | ofNat n =>
    have raw : bvOfInt 128 (.ofNat n) = BitVec.ofNat 128 n := by
      change BitVec.ofNat 128 (n % 2^128) = _
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.mod_mod]
    simp only [raw, Bool.false_eq_true, ite_false]
    by_cases big : (340282366920938463463374607431768211456:Int) ≤ (n:Int)
    · simp [Int.not_lt.mpr (Int.natCast_nonneg n), big, Nat.min_eq_left (show limit ≤ n by unfold limit; omega)]
      rfl
    · have h : n < 2^128 := by omega
      rw [trunc n h]
      by_cases small : n < 2^64
      · simp [Int.not_lt.mpr (Int.natCast_nonneg n), big, Nat.mod_eq_of_lt small, Nat.min_eq_right (show n ≤ limit by unfold limit; omega), word]
      · have ne : BitVec.ofNat 128 (n % 2^64) ≠ BitVec.ofNat 128 n := by
          intro he
          have he' := congrArg BitVec.toNat he
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at he'
          omega
        simp [Int.not_lt.mpr (Int.natCast_nonneg n), big, ne, Nat.min_eq_left (show limit ≤ n by unfold limit; omega)]
        rfl

theorem decode (n : Nat) (h : n ≤ limit) : decodeScalar (word n) = (n : Int) := by
  change Int.ofNat (truncateBits .isize (BitVec.ofNat 128 n)).toNat = _
  unfold limit at h
  rw [trunc n (by omega), Nat.mod_eq_of_lt (by omega : n < 2^64)]
  simp [Nat.mod_eq_of_lt (show n < 2^128 by omega)]

abbrev ty := MirTy.int .isize false
noncomputable def call (m : MemoryState) (op : CoreCallOp) (a b : Nat) :=
  execCoreContractOpInfallible m op [(ty, .scalar (word a)), (ty, .scalar (word b))] ty

theorem sub (m : MemoryState) (a b : Nat) (ha : a ≤ limit) (hb : b ≤ limit) :
    call m (.numSaturatingSub .isize false) a b = .ok (.scalar (word (a-b)), m) := by
  change (match saturateScalar .isize false (decodeScalar (word a) - decodeScalar (word b)) with
          | .error k => Except.error k
          | .ok sv => Except.ok (Val.scalar sv, m)) = _
  rw [decode a ha, decode b hb, sat]
  have eq : min limit ((a:Int) - b).toNat = a - b := by omega
  rw [eq]

theorem add (m : MemoryState) (a b : Nat) (ha : a ≤ limit) (hb : b ≤ limit) :
    call m (.numSaturatingAdd .isize false) a b = .ok (.scalar (word (min limit (a + b))), m) := by
  change (match saturateScalar .isize false (decodeScalar (word a) + decodeScalar (word b)) with
          | .error k => Except.error k
          | .ok sv => Except.ok (Val.scalar sv, m)) = _
  rw [decode a ha, decode b hb, sat]
  rfl

theorem mul (m : MemoryState) (a b : Nat) (ha : a ≤ limit) (hb : b ≤ limit) :
    call m (.numSaturatingMul .isize false) a b = .ok (.scalar (word (min limit (a * b))), m) := by
  change (match saturateScalar .isize false (decodeScalar (word a) * decodeScalar (word b)) with
          | .error k => Except.error k
          | .ok sv => Except.ok (Val.scalar sv, m)) = _
  rw [decode a ha, decode b hb, sat]
  rfl

#print axioms sub
#print axioms add
#print axioms mul
end Word64
