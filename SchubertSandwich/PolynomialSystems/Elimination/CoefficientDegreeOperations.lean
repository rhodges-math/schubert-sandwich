import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegreeMeasure
import SchubertSandwich.PolynomialSystems.Elimination.Homogenization
import SchubertSandwich.PolynomialSystems.Elimination.NestedCoefficients
import Mathlib.Algebra.Polynomial.HasseDeriv

/-! # Preserving base-degree bounds under coefficient access and substitution -/

namespace PolynomialSystems

open MvPolynomial

variable {R S σ τ : Type*} [CommRing R] [CommRing S]

namespace DegreeMeasure

/-- Each multivariate coefficient satisfies the common degree cap. -/
theorem mvCoeff_degree_le (D : DegreeMeasure R) (p : MvPolynomial σ R) (e : σ →₀ ℕ) :
    D.degree (p.coeff e) ≤ D.mvCoeffDegree p := (D.mvCoeffDegree_le_iff p _).mp le_rfl e

/-- Each univariate coefficient satisfies the common degree cap. -/
theorem polyCoeff_degree_le (D : DegreeMeasure R) (p : Polynomial R) (k : ℕ) :
    D.degree (p.coeff k) ≤ D.polyCoeffDegree p := (D.polyCoeffDegree_le_iff p _).mp le_rfl k

/-- A map of coefficient rings preserves bounds if it preserves coefficient degrees. -/
theorem mvCoeffDegree_map_le (D : DegreeMeasure R) (E : DegreeMeasure S) (f : R →+* S)
    (h : ∀ r, E.degree (f r) ≤ D.degree r) (p : MvPolynomial σ R) :
    E.mvCoeffDegree (map f p) ≤ D.mvCoeffDegree p := by
  apply (E.mvCoeffDegree_le_iff _ _).mpr
  intro e
  rw [coeff_map]
  exact (h _).trans (D.mvCoeff_degree_le p e)

/-- Renaming variables can combine coefficients within the same degree cap. -/
theorem mvCoeffDegree_rename_le (D : DegreeMeasure R) (p : MvPolynomial σ R)
    (f : σ → τ) (hf : Function.Injective f) : D.mvCoeffDegree (rename f p) ≤ D.mvCoeffDegree p := by
  apply (D.mvCoeffDegree_le_iff _ _).mpr
  intro e
  by_cases he : (rename f p).coeff e = 0
  · rw [he, D.degree_zero]
    exact Nat.zero_le _
  · obtain ⟨r, rfl, _⟩ := coeff_rename_ne_zero f p e he
    rw [coeff_rename_mapDomain f hf]
    exact D.mvCoeff_degree_le p r

/-- A multivariate indeterminate has coefficient degree zero. -/
theorem mvCoeffDegree_X (D : DegreeMeasure R) (i : σ) :
    D.mvCoeffDegree (X (R := R) i) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply (D.mvCoeffDegree_le_iff _ _).mpr
  intro e
  rw [coeff_X]
  split
  · rw [D.degree_one]
  · rw [D.degree_zero]

/-- A partial derivative does not increase the degree of its coefficients. -/
theorem mvCoeffDegree_pderiv_le (D : DegreeMeasure R) (p : MvPolynomial σ R) (i : σ) :
    D.mvCoeffDegree (pderiv i p) ≤ D.mvCoeffDegree p := by
  apply (D.mvCoeffDegree_le_iff _ _).mpr
  intro e
  rw [coeff_pderiv, ← Nat.cast_succ]
  apply (D.degree_mul _ _).trans
  rw [D.degree_natCast, Nat.add_zero]
  exact D.mvCoeff_degree_le _ _

/-- Taking a Hasse derivative preserves the coefficient degree cap. -/
theorem polyCoeffDegree_hasseDeriv_le (D : DegreeMeasure R) (p : Polynomial R) (k : ℕ) :
    D.polyCoeffDegree (Polynomial.hasseDeriv k p) ≤ D.polyCoeffDegree p := by
  apply (D.polyCoeffDegree_le_iff _ _).mpr
  intro e
  rw [Polynomial.hasseDeriv_coeff]
  apply (D.degree_mul _ _).trans
  simp only [D.degree_natCast, Nat.zero_add]
  exact D.polyCoeff_degree_le _ _

/-- Taking a derivative preserves the coefficient degree cap. -/
theorem polyCoeffDegree_derivative_le (D : DegreeMeasure R) (p : Polynomial R) :
    D.polyCoeffDegree p.derivative ≤ D.polyCoeffDegree p := by
  apply (D.polyCoeffDegree_le_iff _ _).mpr
  intro e
  rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
  apply (D.degree_mul _ _).trans
  simp only [D.degree_natCast, Nat.add_zero]
  exact D.polyCoeff_degree_le _ _

/-- A degree bound is read before or after dropping one coordinate by a coefficient address. -/
theorem mvCoeffDegree_optionCoeff_le (D : DegreeMeasure R) (p : MvPolynomial (Option σ) R) (k : ℕ) :
    D.mvCoeffDegree ((optionEquivLeft R σ p).coeff k) ≤ D.mvCoeffDegree p := by
  apply (D.mvCoeffDegree_le_iff _ _).mpr
  intro e
  rw [optionEquivLeft_coeff_coeff]
  exact D.mvCoeff_degree_le _ _

/-- An iterated coefficient read cannot raise the base-degree bound. -/
theorem mvCoeffDegree_nestedCoefficient_le (D : DegreeMeasure R)
    (p : MvPolynomial σ (Polynomial (Polynomial R))) (k j : ℕ) :
    D.mvCoeffDegree (nestedCoefficient p k j) ≤
      (D.polyCoefficients.polyCoefficients).mvCoeffDegree p := by
  apply (D.mvCoeffDegree_le_iff _ _).mpr
  intro e
  rw [coeff_nestedCoefficient]
  exact (D.polyCoeff_degree_le _ _).trans ((D.polyCoefficients.polyCoeff_degree_le _ _).trans
    ((D.polyCoefficients.polyCoefficients).mvCoeff_degree_le _ _))

/-- Substitution of univariate polynomials adds at most the input degree
times the maximum base degree of a substituted coefficient. -/
theorem polyCoeffDegree_aeval_le (D : DegreeMeasure R) (p : MvPolynomial σ R) (u : σ → Polynomial R)
    (B : ℕ) (hU : ∀ i, D.polyCoeffDegree (u i) ≤ B) :
    D.polyCoeffDegree (aeval u p) ≤ D.mvCoeffDegree p + p.totalDegree * B := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply D.polyCoefficients.degree_sum_le
  intro e he
  rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
  apply (D.polyCoefficients.degree_mul _ _).trans
  apply Nat.add_le_add ((D.polyCoeffDegree_const_le _).trans (D.mvCoeff_degree_le _ _))
  refine (D.polyCoefficients.degree_prod_le _ _ (fun i => e i * B) (fun i _ => ?_)).trans ?_
  · exact (D.polyCoefficients.degree_pow _ _).trans (Nat.mul_le_mul_left _ (hU i))
  · rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (le_totalDegree he)

end DegreeMeasure

end PolynomialSystems
