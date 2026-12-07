import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Separability and root identity under specialization -/

namespace PolynomialSystems

open Polynomial

private theorem clear_polynomial_denominators {A F : Type*} [CommRing A] [IsDomain A]
    [Field F] [Algebra A F] [IsFractionRing A F] (p : Polynomial F) :
    ∃ a : A, a ≠ 0 ∧ ∃ q : Polynomial A,
      q.map (algebraMap A F) = C (algebraMap A F a) * p := by
  classical
  let a := IsLocalization.commonDenom (nonZeroDivisors A) p.support p.coeff
  let q := ∑ i : p.support, monomial i.val
    (IsLocalization.integerMultiple (nonZeroDivisors A) p.support p.coeff i)
  refine ⟨a.val, nonZeroDivisors.coe_ne_zero a, q, ?_⟩
  rw [show q = ∑ i : p.support, monomial i.val
    (IsLocalization.integerMultiple (nonZeroDivisors A) p.support p.coeff i) from rfl]
  rw [← Polynomial.coe_mapRingHom, map_sum]
  conv_rhs => rw [p.as_sum_support, Finset.mul_sum, ← Finset.sum_coe_sort p.support]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coe_mapRingHom, map_monomial, IsLocalization.map_integerMultiple, C_mul_monomial]
  rw [Submonoid.smul_def, Algebra.smul_def]

end PolynomialSystems
