import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TaylorPanel
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Dense Taylor panel operations in centered coordinates -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

/-- Each shifted coefficient is a bounded sum of scalar powers. -/
theorem taylor_coeff_dense {R : Type*} [CommSemiring R] (p : R[X]) (a : R) (n j : ℕ)
    (h : p.natDegree ≤ n) :
    (p.taylor a).coeff j =
      ∑ i ∈ range (n + 1), ((i + j).choose j : R) * p.coeff (i + j) * a ^ i := by
  rw [taylor_coeff]
  have hd : (hasseDeriv j p).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  exact sum_congr rfl fun i _ => by rw [hasseDeriv_coeff]

/-- Shift before taking truncated powers, so every coefficient below the panel
order can be read from the same fixed-size convolution bank. -/
theorem quotientGeometricPolynomial_taylor {K : Type*} [Field K]
    (numerator denominator : K[X]) (a : K) (order : ℕ) :
    (quotientGeometricPolynomial numerator denominator a order).taylor a =
      let A := numerator.taylor a
      let B := denominator.taylor a
      let inv := (B.coeff 0)⁻¹
      A * C inv * ∑ j ∈ range (order + 1), (1 - C inv * B) ^ j := by
  let shift := taylorAlgHom a
  simp only [taylor_coeff_zero, quotientGeometricPolynomial, quotientResidual]
  change shift (numerator * C (denominator.eval a)⁻¹ *
    ∑ j ∈ range (order + 1), (1 - C (denominator.eval a)⁻¹ * denominator) ^ j) = _
  simp only [map_mul, map_sum, map_pow, map_sub, map_one, shift, taylorAlgHom_apply, taylor_C]

end PolynomialSystems
