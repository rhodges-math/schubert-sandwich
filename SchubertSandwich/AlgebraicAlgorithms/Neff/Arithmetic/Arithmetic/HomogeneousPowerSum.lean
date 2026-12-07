import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ScaledPolynomials

/-! # Sum polynomial powers without multiplying all the denominators -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

/-- Every term in the geometric phase is scaled to the highest denominator power. -/
noncomputable def powerSum (p : GaussianScaledPolynomial) (order : ℕ) : GaussianScaledPolynomial :=
  ⟨∑ j ∈ range (order + 1),
    C ((p.denominator ^ (order - j) : ℕ) : GaussianNumerator) * p.numerator ^ j,
    p.denominator ^ order, Nat.pow_pos p.denominator_pos⟩

private theorem one_div_pow_scale {K : Type*} [Field K] {d : K} (hd : d ≠ 0)
    {j order : ℕ} (hj : j ≤ order) :
    1 / d ^ order * d ^ (order - j) = (1 / d) ^ j := by
  rw [one_div_pow]
  field_simp [hd]
  rw [← pow_add, Nat.sub_add_cancel hj]

private theorem mappedPowerSumTerm (p : GaussianScaledPolynomial) (j order : ℕ) :
    (C ((p.denominator ^ (order - j) : ℕ) : GaussianNumerator) * p.numerator ^ j).map
      gaussianNumeratorEmbedding =
      C (((algebraMap ℚ GaussianRational) (p.denominator : ℚ)) ^ (order - j)) *
        (p.numerator.map gaussianNumeratorEmbedding) ^ j := by
  rw [Polynomial.map_mul, Polynomial.map_pow, map_C]
  have h : gaussianNumeratorEmbedding ((p.denominator ^ (order - j) : ℕ) : GaussianNumerator) =
      ((algebraMap ℚ GaussianRational) (p.denominator : ℚ)) ^ (order - j) := by
    simp only [Nat.cast_pow, map_pow, map_natCast]
  rw [h]

private theorem valuePower (p : GaussianScaledPolynomial) (j : ℕ) :
    p.value ^ j = C ((1 / (algebraMap ℚ GaussianRational) (p.denominator : ℚ)) ^ j) *
      (p.numerator.map gaussianNumeratorEmbedding) ^ j := by
  rw [value, mul_pow, ← C_pow, map_div₀, map_one]

/-- The common-denominator powers evaluate to the exact Taylor residual sum. -/
theorem value_powerSum (p : GaussianScaledPolynomial) (order : ℕ) :
    (p.powerSum order).value = ∑ j ∈ range (order + 1), p.value ^ j := by
  let d := (algebraMap ℚ GaussianRational) (p.denominator : ℚ)
  have hd : d ≠ 0 := by
    dsimp only [d]
    apply map_ne_zero (algebraMap ℚ GaussianRational) |>.mpr
    exact_mod_cast p.denominator_pos.ne'
  rw [value]
  have hscale : (algebraMap ℚ GaussianRational) (1 / ((p.powerSum order).denominator : ℚ)) =
      1 / d ^ order := by
    dsimp only [d, powerSum]
    rw [Nat.cast_pow, map_div₀, map_pow, map_one]
  rw [hscale]
  change C (1 / d ^ order) * ((∑ j ∈ range (order + 1),
    C ((p.denominator ^ (order - j) : ℕ) : GaussianNumerator) * p.numerator ^ j).map
      gaussianNumeratorEmbedding) = _
  rw [Polynomial.map_sum, mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mappedPowerSumTerm, valuePower]
  change C (1 / d ^ order) * (C (d ^ (order - j)) * (p.numerator.map gaussianNumeratorEmbedding)
    ^ j) =
    C ((1 / d) ^ j) * (p.numerator.map gaussianNumeratorEmbedding) ^ j
  rw [← mul_assoc, ← C_mul, one_div_pow_scale hd (Nat.le_of_lt_succ (mem_range.mp hj))]

end PolynomialSystems.GaussianScaledPolynomial
