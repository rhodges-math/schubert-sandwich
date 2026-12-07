import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! # Bidegree bounds for polynomial factors -/

namespace PolynomialSystems

open Polynomial

variable {R : Type*} [CommSemiring R]

/-- Swapping two polynomial variables transposes the coefficient array. -/
theorem coeff_coeff_bivariate_swap (p : Polynomial (Polynomial R)) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [coeff_add, hp, hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : n = i <;> by_cases hj : m = j <;> simp [coeff_monomial, hi, hj]

/-- All degrees of coefficient polynomials are bounded if and only if
the same bound holds for the degree after swapping the variables. -/
theorem natDegree_bivariate_swap_le_iff (p : Polynomial (Polynomial R)) (bound : ℕ) :
    (Bivariate.swap p).natDegree ≤ bound ↔ ∀ i, (p.coeff i).natDegree ≤ bound := by
  constructor
  · intro h i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [← coeff_coeff_bivariate_swap]
    rw [natDegree_le_iff_coeff_eq_zero.mp h j hj, coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [coeff_coeff_bivariate_swap, natDegree_le_iff_coeff_eq_zero.mp (h i) j hj, coeff_zero]

/-- A divisor of a nonzero bivariate polynomial inherits bounds on the
degrees of all coefficient polynomials. -/
theorem coeff_natDegree_le_of_dvd [IsDomain R] {p q : Polynomial (Polynomial R)} {bound : ℕ}
    (hdvd : p ∣ q) (hq : q ≠ 0) (hbound : ∀ i, (q.coeff i).natDegree ≤ bound) :
    ∀ i, (p.coeff i).natDegree ≤ bound := by
  apply (natDegree_bivariate_swap_le_iff p bound).mp
  exact (natDegree_le_of_dvd (map_dvd Bivariate.swap hdvd)
    (fun h => hq (Bivariate.swap.injective (h.trans Bivariate.swap.map_zero.symm)))).trans
    ((natDegree_bivariate_swap_le_iff q bound).mpr hbound)

end PolynomialSystems
