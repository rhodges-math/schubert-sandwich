import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.WeightedRationalPower
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.RationalContourSigns

/-! # Homogeneous composition for a rational affine contour side -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

/-- A dense homogeneous composition uses one denominator throughout the sum. -/
noncomputable def homogeneousCompose (p a : GaussianScaledPolynomial) (degree : ℕ) :
    GaussianScaledPolynomial :=
  ⟨∑ i ∈ range (degree + 1), C (p.numerator.coeff i) * a.numerator ^ i *
      C ((a.denominator ^ (degree - i) : ℕ) : GaussianNumerator),
    p.denominator * a.denominator ^ degree,
    Nat.mul_pos p.denominator_pos (Nat.pow_pos a.denominator_pos)⟩

/-- Each summand is supported at the product of the source bound and the inner degree. -/
theorem homogeneousCompose_natDegree_le (p a : GaussianScaledPolynomial) (degree : ℕ) :
    (homogeneousCompose p a degree).numerator.natDegree ≤ degree * a.numerator.natDegree := by
  change (∑ i ∈ range (degree + 1), C (p.numerator.coeff i) * a.numerator ^ i *
    C ((a.denominator ^ (degree - i) : ℕ) : GaussianNumerator)).natDegree ≤
      degree * a.numerator.natDegree
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have h := natDegree_mul_le (p := C (p.numerator.coeff j)) (q := a.numerator ^ j)
  rw [natDegree_C, Nat.zero_add] at h
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.add_zero]
  exact h.trans (natDegree_pow_le_of_le j le_rfl |>.trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))

private theorem value_natDegree_bound (p : GaussianScaledPolynomial) :
    p.value.natDegree ≤ p.numerator.natDegree := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, Nat.zero_add]
  exact natDegree_map_le

private theorem scaledComposeScalar {K : Type*} [Field K] {D B : K}
    (hD : D ≠ 0) (hB : B ≠ 0) (z : K) {i d : ℕ} (hi : i ≤ d) :
    (1 / (D * B ^ d)) * z * B ^ (d - i) = (1 / D) * z * (1 / B) ^ i := by
  have e : B ^ (d - i) * B ^ i = B ^ d := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [div_pow, one_pow]
  field_simp
  linear_combination z * e

/-- The integer homogeneous polynomial evaluates to exact rational composition. -/
theorem homogeneousCompose_value {p : GaussianScaledPolynomial}
    (a : GaussianScaledPolynomial) {degree : ℕ} (hdegree : p.numerator.natDegree ≤ degree) :
    (homogeneousCompose p a degree).value = p.value.comp a.value := by
  let f := gaussianNumeratorEmbedding
  let F := algebraMap ℚ GaussianRational
  let D := F (p.denominator : ℚ)
  let B := F (a.denominator : ℚ)
  let A := a.numerator.map f
  have hD : D ≠ 0 := map_ne_zero F |>.mpr (by exact_mod_cast p.denominator_pos.ne')
  have hB : B ≠ 0 := map_ne_zero F |>.mpr (by exact_mod_cast a.denominator_pos.ne')
  have hv : p.value = ∑ i ∈ range (degree + 1), C (p.value.coeff i) * X ^ i := by
    simp_rw [C_mul_X_pow_eq_monomial]
    exact p.value.as_sum_range' _ (Nat.lt_succ_of_le ((value_natDegree_bound p).trans hdegree))
  have hc (i : ℕ) : p.value.coeff i = (1 / D) * f (p.numerator.coeff i) := by
    rw [value, coeff_C_mul, coeff_map]
    change F (1 / (p.denominator : ℚ)) * _ = _
    rw [map_div₀, map_one]
  have hval : a.value = C (1 / B) * A := by
    change C (F (1 / (a.denominator : ℚ))) * A = _
    rw [map_div₀, map_one]
  have lhs :
      (homogeneousCompose p a degree).value =
        C (1 / (D * B ^ degree)) *
          ∑ i ∈ range (degree + 1), C (f (p.numerator.coeff i)) * A ^ i *
            C (B ^ (degree - i)) := by
    simp only [value, homogeneousCompose, f, F, D, B, A, Nat.cast_mul, Nat.cast_pow,
      map_div₀, map_one, map_mul, map_pow, map_natCast, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_natCast, map_C]
  rw [lhs, hv, Polynomial.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [mul_comp, C_comp, pow_comp, X_comp, hc, hval, mul_pow, ← C_pow]
  have h := scaledComposeScalar hD hB (f (p.numerator.coeff i))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  calc
    _ = C ((1 / (D * B ^ degree)) * f (p.numerator.coeff i) * B ^ (degree - i)) * A ^ i := by
      simp only [map_mul]
      ring
    _ = _ := by
      rw [h]
      simp only [map_mul]
      ring

/-- The real and imaginary words for the two affine coefficients share one denominator. -/
noncomputable def affinePolynomial (left direction : GaussianFraction) : GaussianScaledPolynomial :=
  (constant left).add ((constant direction).mul ⟨X, 1, Nat.one_pos⟩)

/-- The encoded affine substitution has the given constant and linear Gaussian fraction
coefficients. -/
@[simp] theorem affinePolynomial_value (left direction : GaussianFraction) :
    (affinePolynomial left direction).value = C left.value + C direction.value * X := by
  simp only [affinePolynomial, value_add, value_mul, value_constant]
  congr 2
  simp [value]

/-- The homogeneous composition on the affine parameter is the contour's line polynomial. -/
theorem homogeneousCompose_line_value {p : GaussianScaledPolynomial} (left right : GaussianFraction)
    {degree : ℕ} (hdegree : p.numerator.natDegree ≤ degree) :
    (homogeneousCompose p (affinePolynomial left (right.add left.neg)) degree).value =
      rationalLinePolynomial p.value left.value right.value := by
  rw [homogeneousCompose_value _ hdegree, affinePolynomial_value, GaussianFraction.value_add,
    GaussianFraction.value_neg, rationalLinePolynomial, sub_eq_add_neg]

end PolynomialSystems.GaussianScaledPolynomial

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

/-- The modular weighted numerator is the reduction of the homogeneous composition. -/
theorem homogeneousCompose_mod (q : ℕ) (p a : GaussianScaledPolynomial) (degree : ℕ) :
    weightedPowerSumMod degree (p.numerator.map (gaussianWordReduction q)) a.denominator
      (a.numerator.map (gaussianWordReduction q)) =
      (p.homogeneousCompose a degree).numerator.map (gaussianWordReduction q) := by
  simp only [weightedPowerSumMod, GaussianScaledPolynomial.homogeneousCompose, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, map_C, map_natCast,
      Nat.cast_pow, coeff_map, map_mul,
    map_pow]
  apply Finset.sum_congr rfl
  intro i _
  ring

end RelativizedClasses
