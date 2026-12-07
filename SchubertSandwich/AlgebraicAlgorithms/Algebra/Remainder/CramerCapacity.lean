import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.RemainderCramer

/-! # Polynomial signed bounds for determinant remainder coefficients -/

namespace RelativizedClasses

open Polynomial PolynomialSystems Matrix
open scoped Polynomial BigOperators

/-- Both original and replaced-column determinant words use this common bit bound. -/
def remainderDeterminantBits (size coefficientBits : ℕ) : ℕ :=
  (size + coefficientBits) * size

/-- A dot product of the Cramer words and one source-coefficient word uses this bound. -/
def remainderNumeratorBits (size coefficientBits : ℕ) : ℕ :=
  size + remainderDeterminantBits size coefficientBits + coefficientBits

/-- Replacing a column by the basis vector preserves the common coefficient envelope. -/
theorem remainderCramerWordMatrix_entry_bound {p q : ℤ[X]} (degree active slot size
    coefficientBits : ℕ)
    (hp : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ coefficientBits)
    (hq : ∀ j, |q.coeff j| ≤ (2 : ℤ) ^ coefficientBits) (row col : Fin size) :
    |remainderCramerWordMatrix p q degree active slot size row col| ≤ (2 : ℤ) ^
      coefficientBits := by
  unfold remainderCramerWordMatrix
  split
  · split
    · rw [abs_one]
      exact one_le_pow₀ (by decide)
    · rw [abs_zero]
      positivity
  · exact integerRemainderFrame_entry_bound degree size coefficientBits hp hq row col

/-- All determinant words fit the same signed bound. -/
theorem remainderCramerWordMatrix_det_bound {p q : ℤ[X]} (degree active slot size
    coefficientBits : ℕ)
    (hp : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ coefficientBits)
    (hq : ∀ j, |q.coeff j| ≤ (2 : ℤ) ^ coefficientBits) :
    |(remainderCramerWordMatrix p q degree active slot size).det| ≤
      (2 : ℤ) ^ remainderDeterminantBits size coefficientBits := by
  let M := remainderCramerWordMatrix p q degree active slot size
  have hsize : (size : ℤ) ≤ 2 ^ size := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    |M.det| ≤ ((size : ℤ) * 2 ^ coefficientBits) ^ size :=
      LinearProgramming.abs_int_det_le_pow _ _ (by positivity)
        (remainderCramerWordMatrix_entry_bound degree active slot size coefficientBits hp hq)
    _ ≤ ((2 : ℤ) ^ size * 2 ^ coefficientBits) ^ size :=
      pow_le_pow_left₀ (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by decide) _))
        (mul_le_mul_of_nonneg_right hsize (pow_nonneg (by decide) _)) _
    _ = _ := by rw [← pow_add, ← pow_mul, remainderDeterminantBits]

/-- The numerator's finite coefficient sum adds only the matrix dimension to the word bound. -/
theorem integerRemainderNumerator_bound {p q : ℤ[X]} (degree size coefficientBits k : ℕ)
    (hs : p.natDegree + q.natDegree ≤ size)
    (hp : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ coefficientBits)
    (hq : ∀ j, |q.coeff j| ≤ (2 : ℤ) ^ coefficientBits) :
    |(integerRemainderNumerator p q degree size).coeff k| ≤ (2 : ℤ) ^ remainderNumeratorBits size
      coefficientBits := by
  rw [integerRemainderNumerator_coeff]
  let A := remainderCoefficientCount (p.map (Int.castRingHom ℚ)) (q.map (Int.castRingHom ℚ)) degree
  let term := fun j : Fin A =>
    (remainderCramerWordMatrix p q degree A j.val size).det *
      (if j.val < q.natDegree - degree then
        if j.val ≤ k then p.coeff (k - j.val) else 0
      else if j.val - (q.natDegree - degree) ≤ k then
        q.coeff (k - (j.val - (q.natDegree - degree))) else 0)
  let T := remainderDeterminantBits size coefficientBits
  let C := (2 : ℤ) ^ (T + coefficientBits)
  have hA : A ≤ size := by
    dsimp only [A, remainderCoefficientCount]
    have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    simp only [natDegree_map_eq_of_injective hf]
    omega
  have hAtwo : (A : ℤ) ≤ 2 ^ size := by
    exact_mod_cast hA.trans Nat.lt_two_pow_self.le
  change |∑ j : Fin A, term j| ≤ _
  calc
    _ ≤ ∑ j : Fin A, |term j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin A, C := by
      apply Finset.sum_le_sum
      intro j _
      dsimp only [term, C]
      rw [abs_mul, pow_add]
      apply mul_le_mul (remainderCramerWordMatrix_det_bound degree A j.val size coefficientBits
        hp hq)
      · split_ifs <;> first
        | exact hp _
        | exact hq _
        | rw [abs_zero]; positivity
      · exact abs_nonneg _
      · positivity
    _ = (A : ℤ) * C := by simp
    _ ≤ (2 : ℤ) ^ size * C := mul_le_mul_of_nonneg_right hAtwo (pow_nonneg (by decide) _)
    _ = _ := by simp only [C, ← pow_add, remainderNumeratorBits, T, Nat.add_assoc]

end RelativizedClasses
