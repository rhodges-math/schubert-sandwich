import SchubertSandwich.PolynomialSystems.Elimination.CoefficientMagnitudeMeasure
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Bounds

/-! # Univariate coefficient magnitude under derivatives and coefficient reads -/

namespace PolynomialSystems.MagnitudeMeasure

open Polynomial
variable {R : Type*} [CommRing R]

/-- The univariate weight is the sum of coefficient weights over the support. -/
theorem polyWeight_eq_sum (D : MagnitudeMeasure R) (p : Polynomial R) :
    D.polyCoefficients.weight p = ∑ i ∈ p.support, D.weight (p.coeff i) := rfl

/-- A univariate monomial has the weight of its sole coefficient. -/
theorem polyWeight_monomial (D : MagnitudeMeasure R) (i : ℕ) (r : R) :
    D.polyCoefficients.weight (monomial i r) = D.weight r :=
  D.algebraCoeffWeight_single i r

/-- The weight of a constant polynomial is the weight of its coefficient. -/
theorem polyWeight_C (D : MagnitudeMeasure R) (r : R) :
    D.polyCoefficients.weight (C r) = D.weight r := D.polyWeight_monomial 0 r

/-- The univariate indeterminate has unit weight. -/
theorem polyWeight_X (D : MagnitudeMeasure R) :
    D.polyCoefficients.weight (X : Polynomial R) = 1 :=
  (D.polyWeight_monomial 1 1).trans D.weight_one

/-- Each univariate coefficient has weight at most the full polynomial weight. -/
theorem polyWeight_coeff_le (D : MagnitudeMeasure R) (p : Polynomial R) (i : ℕ) :
    D.weight (p.coeff i) ≤ D.polyCoefficients.weight p := D.algebraCoeff_weight_le p.toFinsupp i

/-- The binomial multipliers in a Hasse derivative use at most one bit per
degree of the original polynomial. -/
theorem polyWeight_hasseDeriv_le (D : MagnitudeMeasure R) (p : Polynomial R) (j : ℕ) :
    D.polyCoefficients.weight (hasseDeriv j p) ≤ 2 ^ p.natDegree * D.polyCoefficients.weight p := by
  classical
  conv_lhs => rw [p.as_sum_support, map_sum]
  rw [D.polyWeight_eq_sum p, Finset.mul_sum]
  apply (D.polyCoefficients.weight_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [hasseDeriv_monomial, D.polyWeight_monomial]
  apply (D.weight_mul _ _).trans
  refine Nat.mul_le_mul_right _ ((D.weight_natCast_le _).trans ((Nat.choose_le_two_pow _ _).trans
    ?_))
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (le_natDegree_of_mem_supp _ hi)

/-- Repeated differentiation costs at most the appropriate power of the degree. -/
theorem polyWeight_iterate_derivative_le (D : MagnitudeMeasure R) (p : Polynomial R) (j : ℕ) :
    D.polyCoefficients.weight ((derivative^[j]) p) ≤ 2 ^ (p.natDegree * j) *
      D.polyCoefficients.weight p := by
  induction j with
  | zero => simp only [Function.iterate_zero_apply, Nat.mul_zero, pow_zero, Nat.one_mul, le_refl]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := D.polyWeight_hasseDeriv_le ((derivative^[j]) p) 1
    rw [hasseDeriv_one] at h
    apply h.trans
    have hDegree : ((derivative^[j]) p).natDegree ≤ p.natDegree :=
      (natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)
    apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hDegree) ih).trans
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm p.natDegree]

end PolynomialSystems.MagnitudeMeasure
