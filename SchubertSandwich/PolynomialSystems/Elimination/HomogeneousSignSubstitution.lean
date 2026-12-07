import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousScaling
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Sign.Basic
import Mathlib.Basic.Real.Basic

/-! # Testing polynomial signs in affine coordinates represented by univariate polynomials -/

namespace PolynomialSystems

open MvPolynomial

variable {σ : Type*}

/-- Substitution multiplies the input total-degree bound by the largest
degree of a substituted coordinate. -/
theorem natDegree_substitute_le {R : Type*} [CommRing R]
    (p : MvPolynomial σ R) {d H : ℕ} (hp : p.totalDegree ≤ d)
    (u : σ → Polynomial R) (hu : ∀ i, (u i).natDegree ≤ H) :
    (aeval u p).natDegree ≤ H * d := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Finsupp.prod]
  apply (Polynomial.natDegree_prod_le _ _).trans
  have hdeg : (∑ i ∈ e.support, e i) ≤ d := (le_totalDegree he).trans hp
  calc
    _ ≤ ∑ i ∈ e.support, H * e i := by
      apply Finset.sum_le_sum
      intro i _
      apply Polynomial.natDegree_pow_le.trans
      rw [Nat.mul_comm H]
      exact Nat.mul_le_mul_left _ (hu i)
    _ ≤ H * d := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hdeg

/-- Homogeneity supplies the needed input total-degree bound. -/
theorem natDegree_homogeneous_substitute_le {R : Type*} [CommRing R]
    (p : MvPolynomial σ R) {d H : ℕ} (hp : p.IsHomogeneous d)
    (u : σ → Polynomial R) (hu : ∀ i, (u i).natDegree ≤ H) :
    (aeval u p).natDegree ≤ H * d :=
  natDegree_substitute_le p hp.totalDegree_le u hu

/-- An even total homogenizing degree preserves the sign of the affine evaluation
at any nonzero chart coordinate. -/
theorem sign_aeval_homogenizeAt_of_even [Fintype σ] (p : MvPolynomial σ ℝ) {d : ℕ}
    (hp : p.totalDegree ≤ d) (hd : Even d) (v : Option σ → ℝ) (hv : v none ≠ 0) :
    SignType.sign (aeval v (homogenizeAt d p)) = SignType.sign (aeval (fun i => v (some i) / v
      none) p) := by
  rw [aeval_homogenizeAt_divide p hp v hv, sign_mul]
  rw [sign_eq_one_iff.mpr (lt_of_le_of_ne (hd.pow_nonneg _) (Ne.symm (pow_ne_zero _ hv))), one_mul]

end PolynomialSystems
