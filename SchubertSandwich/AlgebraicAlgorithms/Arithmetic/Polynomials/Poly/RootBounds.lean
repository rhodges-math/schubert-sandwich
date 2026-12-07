import SchubertSandwich.RelativizedClasses.IndexedRootApproximation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.OfFn

/-! # Degree and root multiplicity of the dense polynomial encoding -/

namespace RelativizedClasses

open Polynomial
open scoped BigOperators

/-- A coefficient in the dense window is the given integer. -/
theorem RootApproximationData.coeff_polynomial (input : RootApproximationData)
    (index : Fin (input.degree + 1)) :
    input.polynomial.coeff index.val = (input.coefficient index : ℂ) := by
  classical
  simp only [RootApproximationData.polynomial, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single index]
  · simp
  · intro other _ distinct
    exact ite_eq_right (fun equal => distinct (Fin.ext equal))
  · simp

/-- The encoded degree matches the polynomial degree. -/
theorem RootApproximationData.natDegree_polynomial (input : RootApproximationData) :
    input.polynomial.natDegree = input.degree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro index above
    simp only [RootApproximationData.polynomial, finsetSum_coeff, coeff_monomial]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by have hj := j.isLt; omega)
  · change input.polynomial.coeff (Fin.last input.degree).val ≠ 0
    rw [input.coeff_polynomial]
    exact_mod_cast input.leading_ne_zero

/-- Cauchy's elementary bound when the leading coefficient has norm at least one. -/
theorem root_norm_le_one_add {p : Polynomial ℂ} {root : ℂ} {bound : ℝ}
    (isRoot : p.IsRoot root) (leading : 1 ≤ ‖p.coeff p.natDegree‖)
    (coefficients : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ bound) :
    ‖root‖ ≤ 1 + bound := by
  by_contra! large
  let degree := p.natDegree
  have splitRoot : (∑ i ∈ Finset.range degree, p.coeff i * root ^ i) =
      -(p.coeff degree * root ^ degree) := by
    have zero : p.eval root = 0 := isRoot
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at zero
    exact eq_neg_iff_add_eq_zero.mpr zero
  have sumNonneg : 0 ≤ ∑ i ∈ Finset.range degree, ‖root‖ ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg (norm_nonneg root) i
  have normComparison : ‖root‖ ^ degree < ‖root‖ ^ degree := calc
    ‖root‖ ^ degree ≤ ‖p.coeff degree‖ * ‖root‖ ^ degree := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right leading
        (pow_nonneg (norm_nonneg root) degree)
    _ = ‖∑ i ∈ Finset.range degree, p.coeff i * root ^ i‖ := by
      rw [splitRoot, norm_neg, norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range degree, ‖p.coeff i * root ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range degree, bound * ‖root‖ ^ i := by
      apply Finset.sum_le_sum
      intro i present
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (coefficients i (Finset.mem_range.mp present))
        (pow_nonneg (norm_nonneg root) i)
    _ = bound * (∑ i ∈ Finset.range degree, ‖root‖ ^ i) := by rw [Finset.mul_sum]
    _ ≤ (‖root‖ - 1) * (∑ i ∈ Finset.range degree, ‖root‖ ^ i) :=
      mul_le_mul_of_nonneg_right (by linarith) sumNonneg
    _ = ‖root‖ ^ degree - 1 := by rw [mul_comm, geom_sum_mul]
    _ < ‖root‖ ^ degree := by linarith
  exact (lt_irrefl _ normComparison)

/-- Put both coordinates on the grid used by specified-precision output. -/
noncomputable def floorComplexAtPrecision (root : ℂ) (precision : ℕ) : ComplexDyadicNumerators :=
  let denominator := (2 : ℝ) ^ (precision + 2)
  (⌊denominator * root.re⌋, ⌊denominator * root.im⌋)

private theorem floor_scaled_error (value denominator : ℝ) (positive : 0 < denominator) :
    |((⌊denominator * value⌋ : ℤ) : ℝ) / denominator - value| ≤ 1 / denominator := by
  have hle := Int.floor_le (denominator * value)
  have hlt := Int.lt_floor_add_one (denominator * value)
  rw [show ((⌊denominator * value⌋ : ℤ) : ℝ) / denominator - value =
    (((⌊denominator * value⌋ : ℤ) : ℝ) - denominator * value) / denominator by
      field_simp [positive.ne']]
  rw [abs_div, abs_of_pos positive]
  apply div_le_div_of_nonneg_right _ positive.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quantizing the real and imaginary coordinates together meets the requested precision. -/
theorem floorComplexAtPrecision_error (root : ℂ) (precision : ℕ) :
    ‖(floorComplexAtPrecision root precision).value precision - root‖ ≤
      (1 : ℝ) / (2 : ℝ) ^ (precision + 1) := by
  let denominator := (2 : ℝ) ^ (precision + 2)
  have positive : 0 < denominator := by dsimp [denominator]; positivity
  let error := (floorComplexAtPrecision root precision).value precision - root
  have re : |error.re| ≤ 1 / denominator := floor_scaled_error root.re denominator positive
  have im : |error.im| ≤ 1 / denominator := floor_scaled_error root.im denominator positive
  calc
    ‖error‖ ≤ |error.re| + |error.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / denominator + 1 / denominator := add_le_add re im
    _ = (1 : ℝ) / 2 ^ (precision + 1) := by
      dsimp [denominator]
      rw [show precision + 2 = (precision + 1) + 1 by omega, pow_succ (2 : ℝ) (precision + 1)]
      have hpow : (2 : ℝ) ^ (precision + 1) ≠ 0 := by positivity
      field_simp [hpow]
      norm_num

end RelativizedClasses
