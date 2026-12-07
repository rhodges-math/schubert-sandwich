import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HomogeneousCompose
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.OneMinusSchedule

/-! # The dense coefficient capacity for a quotient's Taylor jet -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

/-- The scalar reciprocal never increases the numerator degree. -/
theorem constant_mul_natDegree_le (a : GaussianFraction) (p : GaussianScaledPolynomial) :
    ((constant a).mul p).numerator.natDegree ≤ p.numerator.natDegree := by
  change (C _ * p.numerator).natDegree ≤ _
  exact natDegree_mul_le.trans_eq (by rw [natDegree_C, zero_add])

/-- The correction by 1 affects only the constant coefficient. -/
theorem one_add_neg_natDegree_le (p : GaussianScaledPolynomial) :
    ((constant (GaussianFraction.ofInt 1 0)).add p.neg).numerator.natDegree
      ≤ p.numerator.natDegree := by
  rw [one_add_neg_eq]
  change (C _ - p.numerator).natDegree ≤ _
  exact (natDegree_sub_le _ _).trans_eq (by rw [natDegree_C, Nat.zero_max])

end PolynomialSystems.GaussianScaledPolynomial