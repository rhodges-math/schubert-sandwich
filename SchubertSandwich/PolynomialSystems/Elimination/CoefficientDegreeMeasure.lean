import SchubertSandwich.PolynomialSystems.Elimination.DegreeMeasure

/-! # Lift a degree measure through layers of polynomial coefficients -/

namespace PolynomialSystems

open MvPolynomial

variable {R σ : Type*} [CommRing R]

namespace DegreeMeasure

/-- Measure only the degrees of the coefficients of a multivariate polynomial. -/
def mvCoeffDegree (D : DegreeMeasure R) (p : MvPolynomial σ R) : ℕ :=
  p.support.sup (fun e => D.degree (p.coeff e))

/-- A multivariate coefficient degree cap holds exactly when it holds coefficientwise. -/
theorem mvCoeffDegree_le_iff (D : DegreeMeasure R) (p : MvPolynomial σ R) (b : ℕ) :
    D.mvCoeffDegree p ≤ b ↔ ∀ e, D.degree (p.coeff e) ≤ b := by
  classical
  unfold mvCoeffDegree
  rw [Finset.sup_le_iff]
  refine ⟨fun h e => ?_, fun h e _ => h e⟩
  by_cases he : e ∈ p.support
  · exact h e he
  · rw [notMem_support_iff.mp he, D.degree_zero]
    exact Nat.zero_le _

/-- A constant multivariate polynomial inherits its coefficient's degree bound. -/
theorem mvCoeffDegree_const_le (D : DegreeMeasure R) (a : R) :
    D.mvCoeffDegree (C (σ := σ) a) ≤ D.degree a := by
  classical
  apply (D.mvCoeffDegree_le_iff _ _).mpr
  intro e
  rw [coeff_C]
  split
  · exact le_rfl
  · rw [D.degree_zero]
    exact Nat.zero_le _

/-- Repeated application tracks the degree in the same base variables through
an arbitrary number of coefficient-ring extensions. -/
def mvCoefficients (D : DegreeMeasure R) (σ : Type*) : DegreeMeasure (MvPolynomial σ R) where
  degree := D.mvCoeffDegree
  degree_zero := by simp [mvCoeffDegree]
  degree_one := by
    apply Nat.eq_zero_of_le_zero
    rw [← map_one (C : R →+* MvPolynomial σ R), ← D.degree_one]
    exact D.mvCoeffDegree_const_le 1
  degree_add := fun p q => by
    apply (D.mvCoeffDegree_le_iff _ _).mpr
    intro e
    change D.degree (p.coeff e + q.coeff e) ≤ _
    exact (D.degree_add _ _).trans (max_le_max ((D.mvCoeffDegree_le_iff _ _).mp le_rfl e)
      ((D.mvCoeffDegree_le_iff _ _).mp le_rfl e))
  degree_mul := fun p q => by
    classical
    apply (D.mvCoeffDegree_le_iff _ _).mpr
    intro e
    rw [coeff_mul]
    apply D.degree_sum_le
    intro s _
    exact (D.degree_mul _ _).trans (Nat.add_le_add ((D.mvCoeffDegree_le_iff _ _).mp le_rfl s.1)
      ((D.mvCoeffDegree_le_iff _ _).mp le_rfl s.2))
  degree_neg := fun p => by
    unfold mvCoeffDegree
    simp only [support_neg, coeff_neg, D.degree_neg]

/-- Measure only the coefficient degrees of a univariate polynomial. -/
def polyCoeffDegree (D : DegreeMeasure R) (p : Polynomial R) : ℕ :=
  p.support.sup (fun e => D.degree (p.coeff e))

/-- A univariate coefficient degree cap holds exactly when it holds coefficientwise. -/
theorem polyCoeffDegree_le_iff (D : DegreeMeasure R) (p : Polynomial R) (b : ℕ) :
    D.polyCoeffDegree p ≤ b ↔ ∀ e, D.degree (p.coeff e) ≤ b := by
  classical
  unfold polyCoeffDegree
  rw [Finset.sup_le_iff]
  refine ⟨fun h e => ?_, fun h e _ => h e⟩
  by_cases he : e ∈ p.support
  · exact h e he
  · rw [Polynomial.notMem_support_iff.mp he, D.degree_zero]
    exact Nat.zero_le _

/-- A constant univariate polynomial inherits its coefficient's degree bound. -/
theorem polyCoeffDegree_const_le (D : DegreeMeasure R) (a : R) :
    D.polyCoeffDegree (Polynomial.C a) ≤ D.degree a := by
  apply (D.polyCoeffDegree_le_iff _ _).mpr
  intro e
  rw [Polynomial.coeff_C]
  split
  · exact le_rfl
  · rw [D.degree_zero]
    exact Nat.zero_le _

/-- The indeterminate has coefficients of degree zero. -/
theorem polyCoeffDegree_X (D : DegreeMeasure R) : D.polyCoeffDegree (Polynomial.X : Polynomial R)
  = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (D.polyCoeffDegree_le_iff _ _).mpr
  intro e
  rw [Polynomial.coeff_X]
  split
  · rw [D.degree_one]
  · rw [D.degree_zero]

/-- The same base-degree estimates hold in a univariate coefficient extension. -/
def polyCoefficients (D : DegreeMeasure R) : DegreeMeasure (Polynomial R) where
  degree := D.polyCoeffDegree
  degree_zero := by simp [polyCoeffDegree]
  degree_one := by
    apply Nat.eq_zero_of_le_zero
    rw [← map_one (Polynomial.C : R →+* Polynomial R), ← D.degree_one]
    exact D.polyCoeffDegree_const_le 1
  degree_add := fun p q => by
    apply (D.polyCoeffDegree_le_iff _ _).mpr
    intro e
    rw [Polynomial.coeff_add]
    exact (D.degree_add _ _).trans (max_le_max ((D.polyCoeffDegree_le_iff _ _).mp le_rfl e)
      ((D.polyCoeffDegree_le_iff _ _).mp le_rfl e))
  degree_mul := fun p q => by
    apply (D.polyCoeffDegree_le_iff _ _).mpr
    intro e
    rw [Polynomial.coeff_mul]
    apply D.degree_sum_le
    intro s _
    exact (D.degree_mul _ _).trans (Nat.add_le_add ((D.polyCoeffDegree_le_iff _ _).mp le_rfl s.1)
      ((D.polyCoeffDegree_le_iff _ _).mp le_rfl s.2))
  degree_neg := fun p => by
    unfold polyCoeffDegree
    simp only [Polynomial.support_neg, Polynomial.coeff_neg, D.degree_neg]

end DegreeMeasure

end PolynomialSystems
