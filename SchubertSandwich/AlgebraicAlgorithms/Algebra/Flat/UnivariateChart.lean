import SchubertSandwich.PolynomialSystems.Elimination.ProjectedChartTests
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # The flattened polynomial ring used by a chart's coefficient blocks -/

namespace PolynomialSystems

open MvPolynomial

/-- The chart parameter becomes the first exponent coordinate of a flat polynomial. -/
noncomputable def flattenUnivariate (b : ℕ) :
    Polynomial (MvPolynomial (Fin b) ℤ) →+* MvPolynomial (Fin (b + 1)) ℤ :=
  (finSuccEquiv ℤ b).symm.toRingHom

/-- This coefficient convention fixes the first digit and retains the full
base-variable exponent vector after it. -/
theorem flattenUnivariate_coeff {b : ℕ} (p : Polynomial (MvPolynomial (Fin b) ℤ))
    (j : ℕ) (e : Fin b →₀ ℕ) :
    (flattenUnivariate b p).coeff (e.cons j) = (p.coeff j).coeff e := by
  rw [← finSuccEquiv_coeff_coeff]
  change (((finSuccEquiv ℤ b) ((finSuccEquiv ℤ b).symm p)).coeff j).coeff e = _
  rw [AlgEquiv.apply_symm_apply]

/-- Homogenized substitution can be performed as one finite sum of products
of the fixed coordinate polynomials. -/
theorem chartSignPolynomial_sum {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (degree : ℕ) (u : Option (Fin n) → Polynomial K) :
    chartSignPolynomial p degree u =
      ∑ e : TruncatedExponent (Fin n) degree, Polynomial.C (p.coeff e.val) *
        (∏ j : Fin n, (u (some j)) ^ e.val j) * (u none) ^ (degree - e.val.degree) := by
  classical
  unfold chartSignPolynomial homogenizeAt
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul, aeval_rename, aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_pow, aeval_X]
  rfl

/-- Map the chart sum into any fixed coefficient representation. -/
theorem chartSignPolynomial_map_sum {K W : Type*} [CommRing K] [CommRing W] {n : ℕ}
    (F : Polynomial K →+* W) (p : MvPolynomial (Fin n) K) (degree : ℕ)
    (u : Option (Fin n) → Polynomial K) :
    F (chartSignPolynomial p degree u) =
      ∑ e : TruncatedExponent (Fin n) degree, F (Polynomial.C (p.coeff e.val)) *
        (∏ j : Fin n, F (u (some j)) ^ e.val j) * F (u none) ^ (degree - e.val.degree) := by
  simp only [chartSignPolynomial_sum, map_sum, map_mul, map_prod, map_pow]

end PolynomialSystems
