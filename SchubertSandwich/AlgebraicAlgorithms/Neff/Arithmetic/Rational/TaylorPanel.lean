
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.QuotientTaylor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourPanel
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # Exact rational arithmetic for the Taylor panel integral -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

/-- Complex arithmetic on pairs of rational coordinates. -/
abbrev GaussianRational := QuadraticAlgebra ℚ (-1) 0

/-- Negativity of −1 provides the nonsquare condition for the Gaussian rational extension. -/
instance gaussianRational_noSquare : Fact (¬ IsSquare (-1 : ℚ)) := ⟨by
  rintro ⟨r, hr⟩
  nlinarith [sq_nonneg r]⟩

namespace GaussianRational

/-- Embed the rational coordinates as complex coordinates. -/
def toComplex : GaussianRational →+* ℂ where
  toFun z := ⟨↑z.re, ↑z.im⟩
  map_zero' := by
    apply Complex.ext <;> simp
  map_one' := by
    apply Complex.ext
    · change (↑(1 : ℚ) : ℝ) = 1
      norm_num
    · change (↑(0 : ℚ) : ℝ) = 0
      norm_num
  map_add' z w := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
  map_mul' z w := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

/-- The Gaussian rational embedding preserves the real coordinate. -/
@[simp] theorem toComplex_re (z : GaussianRational) : (toComplex z).re = z.re := rfl

/-- The Gaussian rational embedding preserves the imaginary coordinate. -/
@[simp] theorem toComplex_im (z : GaussianRational) : (toComplex z).im = z.im := rfl

end GaussianRational

private theorem quotientGeometricPolynomial_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (numerator denominator : K[X]) (center : K) (degree : ℕ) :
    (quotientGeometricPolynomial numerator denominator center degree).map f =
      quotientGeometricPolynomial (numerator.map f) (denominator.map f) (f center) degree := by
  simp only [quotientGeometricPolynomial, quotientResidual, Polynomial.map_mul, map_C, map_inv₀,
    eval_map_apply, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one]

/-- The finite Taylor antiderivative, computed entirely in the coefficient field. -/
noncomputable def quotientTaylorPanel {K : Type*} [Field K] (numerator denominator : K[X])
    (a b : K) (degree : ℕ) : K :=
  let q := (quotientGeometricPolynomial numerator denominator a degree).taylor a
  ∑ j ∈ range (degree + 1),
    q.coeff j * ((b - a) ^ (j + 1) / ((j : K) + 1))

/-- Coefficient-field embeddings preserve the finite panel computation. -/
theorem quotientTaylorPanel_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (numerator denominator : K[X]) (a b : K) (degree : ℕ) :
    f (quotientTaylorPanel numerator denominator a b degree) =
      quotientTaylorPanel (numerator.map f) (denominator.map f) (f a) (f b) degree := by
  unfold quotientTaylorPanel
  simp only [map_sum, map_mul, map_div₀, map_pow, map_sub, map_add, map_natCast, map_one]
  apply Finset.sum_congr rfl
  intro j _
  rw [← coeff_map, map_taylor, quotientGeometricPolynomial_map]

/-- The algebraic panel computation exactly evaluates the analytic Taylor polynomial. -/
theorem quotientTaylorPanel_eq_integral (numerator denominator : ℂ[X]) (a b : ℂ)
    (degree : ℕ) (hden : denominator.eval a ≠ 0) :
    quotientTaylorPanel numerator denominator a b degree =
      contourSegmentIntegral a b (contourTaylor (fun z => numerator.eval z / denominator.eval
        z) a degree) := by
  rw [contourSegmentIntegral_taylor]
  unfold quotientTaylorPanel
  apply Finset.sum_congr rfl
  intro j hj
  rw [contourTaylorCoeff_quotient numerator denominator a degree j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hden, sub_self, zero_pow (by omega), sub_zero]

/-- Rational contour endpoints and coefficients give exactly the complex
Taylor panel used in the estimate. -/
theorem gaussianRationalTaylorPanel_eq_integral (numerator denominator : GaussianRational[X])
    (a b : GaussianRational) (degree : ℕ) (hden : denominator.eval a ≠ 0) :
    GaussianRational.toComplex (quotientTaylorPanel numerator denominator a b degree) =
      contourSegmentIntegral (GaussianRational.toComplex a) (GaussianRational.toComplex b)
        (contourTaylor (fun z => (numerator.map GaussianRational.toComplex).eval z /
          (denominator.map GaussianRational.toComplex).eval z) (GaussianRational.toComplex
            a) degree) := by
  rw [quotientTaylorPanel_map, quotientTaylorPanel_eq_integral]
  rw [eval_map_apply]
  exact (_root_.map_ne_zero GaussianRational.toComplex).mpr hden

end PolynomialSystems
