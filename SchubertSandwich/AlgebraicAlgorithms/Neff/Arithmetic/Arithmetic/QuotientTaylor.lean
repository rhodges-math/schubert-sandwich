
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourTaylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum

/-! # Polynomial computation of the Taylor coefficients of a quotient -/

namespace PolynomialSystems

open Complex Filter Finset Polynomial
open scoped Polynomial Topology BigOperators

/-- The normalized denominator residual vanishes at the center. -/
noncomputable def quotientResidual {K : Type*} [Field K] (denominator : K[X]) (center : K) : K[X] :=
  1 - C (denominator.eval center)⁻¹ * denominator

/-- A geometric sum in the residual computes the Taylor jet of a quotient. -/
noncomputable def quotientGeometricPolynomial {K : Type*} [Field K] (numerator denominator : K[X])
    (center : K) (degree : ℕ) : K[X] :=
  numerator * C (denominator.eval center)⁻¹ *
    ∑ j ∈ range (degree + 1), quotientResidual denominator center ^ j

private theorem quotientGeometric_mul_denominator {K : Type*} [Field K]
    (numerator denominator : K[X]) (center : K) (degree : ℕ) :
    denominator * quotientGeometricPolynomial numerator denominator center degree =
      numerator * (1 - quotientResidual denominator center ^ (degree + 1)) := by
  let R := quotientResidual denominator center
  let S := ∑ j ∈ range (degree + 1), R ^ j
  change denominator * (numerator * C (denominator.eval center)⁻¹ * S) = _
  have hden : 1 - R = C (denominator.eval center)⁻¹ * denominator := by
    simp [R, quotientResidual]
  calc
    _ = numerator * (S * (1 - R)) := by rw [hden]; ring
    _ = _ := by rw [show S * (1 - R) = _ from geom_sum_mul_neg R (degree + 1)]

private theorem polynomialEval_analyticAt (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ p.eval z := by
  have heval : p.eval = fun w => ∑ j ∈ range (p.natDegree + 1), p.coeff j * w ^ j :=
    funext p.eval_eq_sum_range
  rw [heval]
  apply Finset.analyticAt_fun_sum
  intro j _
  fun_prop

private theorem quotientGeometric_analyticOrder (numerator denominator : ℂ[X])
    (center : ℂ) (degree : ℕ) (hden : denominator.eval center ≠ 0) :
    ((degree + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt
      (fun z => numerator.eval z / denominator.eval z -
        (quotientGeometricPolynomial numerator denominator center degree).eval z) center := by
  let R := quotientResidual denominator center
  let A := quotientGeometricPolynomial numerator denominator center degree
  let f := fun z => numerator.eval z / denominator.eval z
  have hf : AnalyticAt ℂ f center := (polynomialEval_analyticAt numerator center).div
    (polynomialEval_analyticAt denominator center) hden
  have hR : AnalyticAt ℂ R.eval center := polynomialEval_analyticAt R center
  have hR0 : R.eval center = 0 := by simp [R, quotientResidual, hden]
  have hRlow : 1 ≤ analyticOrderAt R.eval center :=
    Order.one_le_iff_ne_zero.mpr (hR.analyticOrderAt_ne_zero.mpr hR0)
  have heq : (fun z => f z - A.eval z) =ᶠ[𝓝 center] f * R.eval ^ (degree + 1) := by
    filter_upwards [denominator.continuousAt.eventually_ne hden] with z hz
    have halg := congrArg (Polynomial.eval z)
      (quotientGeometric_mul_denominator numerator denominator center degree)
    change (denominator * A).eval z = (numerator * (1 - R ^ (degree + 1))).eval z at halg
    simp only [eval_mul, eval_sub, eval_one, eval_pow] at halg
    change numerator.eval z / denominator.eval z - A.eval z =
      numerator.eval z / denominator.eval z * R.eval z ^ (degree + 1)
    field_simp [hz]
    linear_combination -halg
  change _ ≤ analyticOrderAt (fun z => f z - A.eval z) center
  rw [analyticOrderAt_congr heq, analyticOrderAt_mul hf (hR.pow _), analyticOrderAt_pow hR]
  calc
    ((degree + 1 : ℕ) : ℕ∞) = (degree + 1) • (1 : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ (degree + 1) • analyticOrderAt R.eval center := nsmul_le_nsmul_right hRlow _
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem iteratedDeriv_eval_polynomial (p : ℂ[X]) (j : ℕ) :
    iteratedDeriv j p.eval = (Polynomial.derivative^[j] p).eval := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show deriv p.eval = p.derivative.eval from funext fun z => p.deriv (x := z), ih]

/-- The coefficients of the translated polynomial coincide with its analytic Taylor coefficients. -/
theorem contourTaylorCoeff_eval_polynomial (p : ℂ[X]) (center : ℂ) (j : ℕ) :
    contourTaylorCoeff p.eval center j = (p.taylor center).coeff j := by
  have hfactor := congrFun (factorial_smul_hasseDeriv (R := ℂ) (k := j)) p
  rw [contourTaylorCoeff, iteratedDeriv_eval_polynomial, ← hfactor, LinearMap.smul_apply,
    taylor_coeff]
  change (evalRingHom center) (j.factorial • hasseDeriv j p) / (j.factorial : ℂ) = _
  have hfactorial : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ hfactorial]
  rfl

/-- The first requested coefficients are obtained by the finite geometric sum, using
only polynomial algebra in the quotient's coefficient field. -/
theorem contourTaylorCoeff_quotient (numerator denominator : ℂ[X])
    (center : ℂ) (degree j : ℕ) (hj : j ≤ degree) (hden : denominator.eval center ≠ 0) :
    contourTaylorCoeff (fun z => numerator.eval z / denominator.eval z) center j =
      ((quotientGeometricPolynomial numerator denominator center degree).taylor center).coeff
        j := by
  let A := quotientGeometricPolynomial numerator denominator center degree
  let f := fun z => numerator.eval z / denominator.eval z
  have hf : AnalyticAt ℂ f center := (polynomialEval_analyticAt numerator center).div
    (polynomialEval_analyticAt denominator center) hden
  have hA := polynomialEval_analyticAt A center
  have horder := quotientGeometric_analyticOrder numerator denominator center degree hden
  have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.sub hA)).mp horder j
    (by omega)
  rw [iteratedDeriv_sub hf.contDiffAt hA.contDiffAt] at hzero
  rw [← contourTaylorCoeff_eval_polynomial, contourTaylorCoeff, contourTaylorCoeff]
  exact congrArg (fun z : ℂ => z / (j.factorial : ℂ)) (sub_eq_zero.mp hzero)

end PolynomialSystems
