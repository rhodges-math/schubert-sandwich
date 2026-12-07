import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.CenteredPanel
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ScaledPolynomials

/-! # Shift an entire Gaussian polynomial with one denominator -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

/-- Scale all translated coefficients to the denominator of the highest power. -/
noncomputable def taylorNumeratorCoeff (p : GaussianScaledPolynomial) (a : GaussianFraction)
    (degree index : ℕ) : GaussianNumerator :=
  ∑ k ∈ range (degree + 1), (((k + index).choose index : ℕ) : GaussianNumerator) *
    p.numerator.coeff (k + index) * (⟨a.real, a.imag⟩ : GaussianNumerator) ^ k *
    ((a.denominator ^ (degree - k) : ℕ) : GaussianNumerator)

/-- The exact shifted coefficient stream with a shared denominator. -/
noncomputable def taylorCommonDenominator (p : GaussianScaledPolynomial) (a : GaussianFraction)
    (degree : ℕ) : GaussianScaledPolynomial :=
  ⟨∑ j ∈ range (degree + 1), monomial j (p.taylorNumeratorCoeff a degree j),
    p.denominator * a.denominator ^ degree,
    Nat.mul_pos p.denominator_pos (Nat.pow_pos a.denominator_pos)⟩

/-- The finite output stream is zero beyond its allocated degree. -/
theorem taylorCommonDenominator_coeff (p : GaussianScaledPolynomial) (a : GaussianFraction)
    (degree index : ℕ) :
    (p.taylorCommonDenominator a degree).numerator.coeff index =
      if index ≤ degree then p.taylorNumeratorCoeff a degree index else 0 := by
  classical
  simp only [taylorCommonDenominator, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [mem_range, Nat.lt_succ_iff]

private theorem scaledTaylorSummand {K : Type*} [Field K] {d b : K}
    (hd : d ≠ 0) (hb : b ≠ 0) (bin z a : K) {k degree : ℕ} (h : k ≤ degree) :
    1 / (d * b ^ degree) * (bin * z * a ^ k * b ^ (degree - k)) =
      bin * (1 / d * z) * (a / b) ^ k := by
  rw [div_pow]
  have he : b ^ (degree - k) * b ^ k = b ^ degree := by
    rw [← pow_add, Nat.sub_add_cancel h]
  field_simp [hd, hb]
  linear_combination (bin * z * a ^ k) * he

private def gaussianScalar : ℚ →+* GaussianRational := algebraMap ℚ GaussianRational

private theorem value_eq_scalar_mul (x : GaussianFraction) :
    x.value =
      gaussianNumeratorEmbedding (⟨x.real, x.imag⟩ : GaussianNumerator) *
        (gaussianScalar (x.denominator : ℚ))⁻¹ := by
  rw [← map_inv₀]
  apply QuadraticAlgebra.ext <;>
    simp only [GaussianFraction.value, gaussianScalar, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul,
      gaussianNumeratorEmbedding_re, gaussianNumeratorEmbedding_im,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, zero_add,
      add_zero, div_eq_mul_inv]

private theorem value_natDegree_le (p : GaussianScaledPolynomial) :
    p.value.natDegree ≤ p.numerator.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [value, coeff_C_mul, coeff_map, coeff_eq_zero_of_natDegree_lt hi, map_zero, mul_zero]

/-- A dense finite translation agrees with ordinary Taylor translation. -/
theorem value_taylorCommonDenominator {p : GaussianScaledPolynomial} (a : GaussianFraction)
    {degree : ℕ} (hdeg : p.numerator.natDegree ≤ degree) :
    (p.taylorCommonDenominator a degree).value = p.value.taylor a.value := by
  let D := gaussianScalar (p.denominator : ℚ)
  let B := gaussianScalar (a.denominator : ℚ)
  let A := gaussianNumeratorEmbedding (⟨a.real, a.imag⟩ : GaussianNumerator)
  have hd : D ≠ 0 := map_ne_zero gaussianScalar |>.mpr (by exact_mod_cast p.denominator_pos.ne')
  have hb : B ≠ 0 := map_ne_zero gaussianScalar |>.mpr (by exact_mod_cast a.denominator_pos.ne')
  have hcoeff (j : ℕ) : p.value.coeff j =
      1 / D * gaussianNumeratorEmbedding (p.numerator.coeff j) := by
    rw [value, coeff_C_mul, coeff_map]
    change gaussianScalar (1 / (p.denominator : ℚ)) * _ = _
    rw [map_div₀, map_one]
  apply Polynomial.ext
  intro j
  rw [value, coeff_C_mul, coeff_map, taylorCommonDenominator_coeff]
  by_cases hj : j ≤ degree
  · rw [ite_eq_left hj, taylor_coeff_dense _ _ degree j (p.value_natDegree_le.trans hdeg)]
    have hden : (((p.taylorCommonDenominator a degree).denominator : ℕ) : ℚ) =
        (p.denominator : ℚ) * (a.denominator : ℚ) ^ degree := by
      simp only [taylorCommonDenominator, Nat.cast_mul, Nat.cast_pow]
    change gaussianScalar (1 / ((p.taylorCommonDenominator a degree).denominator : ℚ)) * _ = _
    rw [hden, map_div₀, map_one, map_mul, map_pow, taylorNumeratorCoeff, map_sum, mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcoeff, value_eq_scalar_mul, ← div_eq_mul_inv]
    simp only [map_mul, map_natCast, map_pow]
    have hn : (((a.denominator ^ (degree - k) : ℕ) : GaussianRational)) = B ^ (degree - k) := by
      simp only [B, Nat.cast_pow, map_natCast]
    rw [hn]
    exact scaledTaylorSummand hd hb _ _ A (Nat.le_of_lt_succ (mem_range.mp hk))
  · rw [ite_eq_right hj, map_zero, mul_zero, coeff_eq_zero_of_natDegree_lt _]
    rw [natDegree_taylor]
    exact (p.value_natDegree_le.trans hdeg).trans_lt (lt_of_not_ge hj)

end PolynomialSystems.GaussianScaledPolynomial
