import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational radial functions and their derivatives

The radial functions `(1-r^2)/(1+r^2)` and `2r/(1+r^2)` have rational first and second
derivatives. Over the reals their denominators are positive, and the rational formulas compute
the derivatives at every rational argument without approximation.
-/

namespace RationalRotations

/-- The diagonal radial function `(1-r^2)/(1+r^2)`. -/
def radialA {K : Type*} [Field K] (r : K) : K := (1 - r ^ 2) / (1 + r ^ 2)

/-- The off-diagonal radial function `2r/(1+r^2)`. -/
def radialU {K : Type*} [Field K] (r : K) : K := 2 * r / (1 + r ^ 2)

/-- The rational first-derivative formula for the diagonal radial function. -/
def radialADeriv {K : Type*} [Field K] (r : K) : K := -4 * r / (1 + r ^ 2) ^ 2

/-- The rational first-derivative formula for the off-diagonal radial function. -/
def radialUDeriv {K : Type*} [Field K] (r : K) : K := 2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2

/-- The rational second-derivative formula for the diagonal radial function. -/
def radialASecond {K : Type*} [Field K] (r : K) : K :=
  4 * (3 * r ^ 2 - 1) / (1 + r ^ 2) ^ 3

/-- The rational second-derivative formula for the off-diagonal radial function. -/
def radialUSecond {K : Type*} [Field K] (r : K) : K :=
  4 * r * (r ^ 2 - 3) / (1 + r ^ 2) ^ 3

/-- The radial denominator is positive at every real argument. -/
theorem radial_denominator_pos (r : ℝ) : 0 < 1 + r ^ 2 := by positivity

/-- The real derivative of the diagonal radial function is its rational formula. -/
theorem hasDerivAt_radialA (r : ℝ) : HasDerivAt radialA (radialADeriv r) r := by
  have hs := (hasDerivAt_id r).pow 2
  have h := ((hasDerivAt_const r 1).sub hs).div
    ((hasDerivAt_const r 1).add hs) (ne_of_gt (radial_denominator_pos r))
  convert h using 1
  · rfl
  · dsimp [radialADeriv]
    field_simp
    ring

/-- The real derivative of the off-diagonal radial function is its rational formula. -/
theorem hasDerivAt_radialU (r : ℝ) : HasDerivAt radialU (radialUDeriv r) r := by
  have hs := (hasDerivAt_id r).pow 2
  have h := ((hasDerivAt_id r).const_mul 2).div
    ((hasDerivAt_const r 1).add hs) (ne_of_gt (radial_denominator_pos r))
  convert h using 1
  · rfl
  · dsimp [radialUDeriv]
    field_simp
    ring

/-- The second real derivative of the diagonal radial function is its rational formula. -/
theorem hasDerivAt_radialADeriv (r : ℝ) :
    HasDerivAt radialADeriv (radialASecond r) r := by
  have hs := (hasDerivAt_id r).pow 2
  have hden := ((hasDerivAt_const r 1).add hs).pow 2
  have h := ((hasDerivAt_id r).const_mul (-4)).div hden
    (pow_ne_zero 2 (ne_of_gt (radial_denominator_pos r)))
  convert h using 1
  · rfl
  · dsimp [radialASecond]
    field_simp
    ring

/-- The second real derivative of the off-diagonal radial function is its rational formula. -/
theorem hasDerivAt_radialUDeriv (r : ℝ) :
    HasDerivAt radialUDeriv (radialUSecond r) r := by
  have hs := (hasDerivAt_id r).pow 2
  have hden := ((hasDerivAt_const r 1).add hs).pow 2
  have h := (((hasDerivAt_const r 1).sub hs).const_mul 2).div hden
    (pow_ne_zero 2 (ne_of_gt (radial_denominator_pos r)))
  convert h using 1
  · rfl
  · dsimp [radialUSecond]
    field_simp
    ring

/-- Rational-to-real casting preserves both radial functions and their first two derivatives. -/
theorem radial_cast (r : ℚ) :
    ((radialA r : ℚ) : ℝ) = radialA (r : ℝ) ∧
      ((radialU r : ℚ) : ℝ) = radialU (r : ℝ) ∧
      ((radialADeriv r : ℚ) : ℝ) = radialADeriv (r : ℝ) ∧
      ((radialUDeriv r : ℚ) : ℝ) = radialUDeriv (r : ℝ) ∧
      ((radialASecond r : ℚ) : ℝ) = radialASecond (r : ℝ) ∧
      ((radialUSecond r : ℚ) : ℝ) = radialUSecond (r : ℝ) := by
  simp only [radialA, radialU, radialADeriv, radialUDeriv, radialASecond, radialUSecond,
    Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_neg, and_self]

/-- Twice the radial argument's absolute value is bounded by its quadratic denominator. -/
theorem two_abs_le_denominator (r : ℝ) : 2 * |r| ≤ 1 + r ^ 2 := by
  nlinarith [sq_nonneg (|r| - 1), sq_abs r]

/-- The numerator of the diagonal radial function is bounded by its denominator. -/
theorem radial_numerator_abs_le (r : ℝ) : |1 - r ^ 2| ≤ 1 + r ^ 2 := by
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

/-- The diagonal radial function has absolute value at most one. -/
theorem abs_radialA_le_one (r : ℝ) : |radialA r| ≤ 1 := by
  rw [radialA, abs_div, abs_of_pos (radial_denominator_pos r)]
  exact (div_le_iff₀ (radial_denominator_pos r)).2 (by
    simpa only [one_mul] using radial_numerator_abs_le r)

/-- The off-diagonal radial function has absolute value at most one. -/
theorem abs_radialU_le_one (r : ℝ) : |radialU r| ≤ 1 := by
  norm_num only [radialU, abs_div, abs_mul, abs_of_pos (radial_denominator_pos r)]
  exact (div_le_iff₀ (radial_denominator_pos r)).2 (by
    simpa only [one_mul] using two_abs_le_denominator r)

/-- The quadratic radial denominator is at most its square. -/
theorem radial_denominator_le_sq (r : ℝ) : 1 + r ^ 2 ≤ (1 + r ^ 2) ^ 2 := by
  have h := pow_le_pow_right₀ (by nlinarith [sq_nonneg r] : (1 : ℝ) ≤ 1 + r ^ 2)
    (by decide : 1 ≤ 2)
  simpa only [pow_one] using h

/-- The square of the radial denominator is at most its cube. -/
theorem radial_denominator_sq_le_cube (r : ℝ) : (1 + r ^ 2) ^ 2 ≤ (1 + r ^ 2) ^ 3 :=
  pow_le_pow_right₀ (by nlinarith [sq_nonneg r]) (by decide)

/-- The first derivative of the diagonal radial function is bounded by four. -/
theorem abs_radialADeriv_le_four (r : ℝ) : |radialADeriv r| ≤ 4 := by
  norm_num only [radialADeriv, abs_div, abs_mul, abs_neg, abs_pow,
    abs_of_pos (radial_denominator_pos r)]
  apply (div_le_iff₀ (pow_pos (radial_denominator_pos r) 2)).2
  nlinarith [two_abs_le_denominator r, radial_denominator_le_sq r,
    radial_denominator_pos r]

/-- The first derivative of the off-diagonal radial function is bounded by four. -/
theorem abs_radialUDeriv_le_four (r : ℝ) : |radialUDeriv r| ≤ 4 := by
  norm_num only [radialUDeriv, abs_div, abs_mul, abs_pow,
    abs_of_pos (radial_denominator_pos r)]
  apply (div_le_iff₀ (pow_pos (radial_denominator_pos r) 2)).2
  nlinarith [radial_numerator_abs_le r, radial_denominator_le_sq r,
    radial_denominator_pos r]

/-- The second derivative of the diagonal radial function is bounded by sixteen. -/
theorem abs_radialASecond_le_sixteen (r : ℝ) : |radialASecond r| ≤ 16 := by
  have hnum : |3 * r ^ 2 - 1| ≤ 3 * r ^ 2 + 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg r], by nlinarith⟩
  norm_num only [radialASecond, abs_div, abs_mul, abs_pow,
    abs_of_pos (radial_denominator_pos r)]
  apply (div_le_iff₀ (pow_pos (radial_denominator_pos r) 3)).2
  nlinarith [radial_denominator_le_sq r, radial_denominator_sq_le_cube r,
    radial_denominator_pos r]

/-- The second derivative of the off-diagonal radial function is bounded by sixteen. -/
theorem abs_radialUSecond_le_sixteen (r : ℝ) : |radialUSecond r| ≤ 16 := by
  have hnum : |r ^ 2 - 3| ≤ 3 * (1 + r ^ 2) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩
  have hprod : 4 * |r| * |r ^ 2 - 3| ≤ 6 * (1 + r ^ 2) ^ 2 := by
    have hmul := mul_le_mul (two_abs_le_denominator r) hnum
      (abs_nonneg (r ^ 2 - 3)) (le_of_lt (radial_denominator_pos r))
    nlinarith
  norm_num only [radialUSecond, abs_div, abs_mul, abs_pow,
    abs_of_pos (radial_denominator_pos r)]
  apply (div_le_iff₀ (pow_pos (radial_denominator_pos r) 3)).2
  nlinarith [radial_denominator_sq_le_cube r,
    pow_pos (radial_denominator_pos r) 3]

end RationalRotations
