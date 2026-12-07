import SchubertSandwich.PolynomialSystems.Elimination.CoefficientMagnitudeMeasure
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Total coefficient magnitudes of multivariate polynomial operations -/

namespace PolynomialSystems.MagnitudeMeasure

open MvPolynomial
variable {R K σ τ : Type*} [CommRing R] [CommRing K]

/-- The multivariate weight is the sum of the weights on its support. -/
theorem mvWeight_eq_sum (D : MagnitudeMeasure R) (p : MvPolynomial σ R) :
    (D.mvCoefficients σ).weight p = ∑ e ∈ p.support, D.weight (p.coeff e) := rfl

/-- A monomial has the weight of its sole coefficient. -/
theorem mvWeight_monomial (D : MagnitudeMeasure R) (e : σ →₀ ℕ) (r : R) :
    (D.mvCoefficients σ).weight (monomial e r) = D.weight r :=
  D.algebraCoeffWeight_single e r

/-- A constant polynomial has the weight of its constant coefficient. -/
theorem mvWeight_C (D : MagnitudeMeasure R) (r : R) :
    (D.mvCoefficients σ).weight (C r) = D.weight r := D.mvWeight_monomial 0 r

/-- Each variable has unit weight. -/
theorem mvWeight_X (D : MagnitudeMeasure R) (j : σ) :
    (D.mvCoefficients σ).weight (X j) = 1 :=
  (D.mvWeight_monomial (Finsupp.single j 1) 1).trans D.weight_one

/-- The weight of a coefficient is bounded by the polynomial's weight. -/
theorem mvWeight_coeff_le (D : MagnitudeMeasure R) (p : MvPolynomial σ R) (e : σ →₀ ℕ) :
    D.weight (p.coeff e) ≤ (D.mvCoefficients σ).weight p := D.algebraCoeff_weight_le p e

/-- One derivative multiplies each coefficient magnitude by at most the
total degree of the original polynomial. -/
theorem mvWeight_pderiv_le (D : MagnitudeMeasure R) (p : MvPolynomial σ R) (j : σ) :
    (D.mvCoefficients σ).weight (pderiv j p) ≤ p.totalDegree * (D.mvCoefficients σ).weight p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [D.mvWeight_eq_sum p, Finset.mul_sum]
  apply ((D.mvCoefficients σ).weight_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e he
  rw [pderiv_monomial, D.mvWeight_monomial, Nat.mul_comm p.totalDegree]
  have hExp : e j ≤ p.totalDegree := by
    by_cases hj : j ∈ e.support
    · exact (Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) hj).trans (le_totalDegree he)
    · rw [Finsupp.notMem_support_iff.mp hj]
      exact Nat.zero_le _
  exact (D.weight_mul _ _).trans (Nat.mul_le_mul_left _ ((D.weight_natCast_le _).trans hExp))

/-- Substitution bounds the contribution of a whole monomial by the
maximum input magnitude to the total degree. -/
theorem weight_eval₂_le (D : MagnitudeMeasure R) (E : MagnitudeMeasure K)
    (φ : R →+* K) (x : σ → K) (p : MvPolynomial σ R) (C : ℕ)
    (hφ : ∀ r, E.weight (φ r) ≤ D.weight r) (hC : 1 ≤ C) (hx : ∀ j, E.weight (x j) ≤ C) :
    E.weight (eval₂ φ x p) ≤ (D.mvCoefficients σ).weight p * C ^ p.totalDegree := by
  classical
  change E.weight (eval₂Hom φ x p) ≤ _
  conv_lhs => rw [p.as_sum, map_sum]
  rw [D.mvWeight_eq_sum p, Finset.sum_mul]
  apply (E.weight_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e he
  rw [eval₂Hom_monomial]
  apply (E.weight_mul _ _).trans
  apply Nat.mul_le_mul (hφ _)
  apply (E.weight_prod_le _ _).trans
  refine (Finset.prod_le_prod (fun j _ => (E.weight_pow_le _ _).trans (Nat.pow_le_pow_left (hx j)
    _))).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one hC) (le_totalDegree he)

end PolynomialSystems.MagnitudeMeasure
