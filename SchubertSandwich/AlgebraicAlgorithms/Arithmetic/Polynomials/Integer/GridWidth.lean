import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridCoefficients

/-! # A common signed bound for Vandermonde and Cramer determinants -/

namespace PolynomialSystems

open Matrix

/-- This width accommodates all Vandermonde powers and a given bound for the samples. -/
def integerGridDeterminantWidth (count sampleBits : ℕ) : ℕ :=
  (count + count * count + sampleBits) * count

private theorem integerGridVandermonde_entry_bound (count sampleBits : ℕ) (i j : Fin count) :
    |integerGridVandermonde count i j| ≤ (2 : ℤ) ^ (count * count + sampleBits) := by
  change |(i.val : ℤ) ^ j.val| ≤ _
  have hstart : (i.val : ℤ) ≤ 2 ^ count := by
    exact_mod_cast (i.isLt.trans_le Nat.lt_two_pow_self.le).le
  calc
    |(i.val : ℤ) ^ j.val| = (i.val : ℤ) ^ j.val := abs_of_nonneg (by positivity)
    _ ≤ ((2 : ℤ) ^ count) ^ j.val := pow_le_pow_left₀ (by positivity) hstart _
    _ = 2 ^ (count * j.val) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (count * count + sampleBits) :=
      pow_le_pow_right₀ (by decide) ((Nat.mul_le_mul_left _ j.isLt.le).trans (Nat.le_add_right _ _))

private theorem integerGridDeterminant_bound {count sampleBits : ℕ}
    (A : Matrix (Fin count) (Fin count) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ (count * count + sampleBits)) :
    |A.det| ≤ (2 : ℤ) ^ integerGridDeterminantWidth count sampleBits := by
  have hc : (count : ℤ) ≤ 2 ^ count := by exact_mod_cast Nat.lt_two_pow_self.le
  have hnonneg : (0 : ℤ) ≤ (count : ℤ) * 2 ^ (count * count + sampleBits) :=
    mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by decide) _)
  calc
    |A.det| ≤ ((count : ℤ) * 2 ^ (count * count + sampleBits)) ^ count :=
      LinearProgramming.abs_int_det_le_pow A _ (by positivity) hA
    _ ≤ ((2 : ℤ) ^ count * 2 ^ (count * count + sampleBits)) ^ count :=
      pow_le_pow_left₀ hnonneg (mul_le_mul_of_nonneg_right hc (by positivity)) _
    _ = (2 : ℤ) ^ integerGridDeterminantWidth count sampleBits := by
      rw [← pow_add, ← pow_mul, integerGridDeterminantWidth, Nat.add_assoc]

/-- One bit-width envelope bounds the denominator and every replaced-column numerator. -/
theorem integerGridCramer_bound {count sampleBits : ℕ} (samples : Fin count → ℤ)
    (hs : ∀ i, |samples i| ≤ (2 : ℤ) ^ sampleBits) :
    (integerGridVandermonde count).det.natAbs ≤ 2 ^ integerGridDeterminantWidth count sampleBits ∧
      ∀ col, |((integerGridVandermonde count).cramer samples col : ℝ)| ≤
        (2 : ℝ) ^ integerGridDeterminantWidth count sampleBits := by
  have den := integerGridDeterminant_bound (sampleBits := sampleBits) (integerGridVandermonde count)
    (integerGridVandermonde_entry_bound count sampleBits)
  constructor
  · rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
    exact den
  · intro col
    rw [Matrix.cramer_apply]
    have h : ∀ i j, |((integerGridVandermonde count).updateCol col samples) i j| ≤
        (2 : ℤ) ^ (count * count + sampleBits) := by
      intro i j
      rw [Matrix.updateCol_apply]
      split
      · exact (hs i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_left _ _))
      · exact integerGridVandermonde_entry_bound count sampleBits i j
    exact_mod_cast integerGridDeterminant_bound _ h

end PolynomialSystems
