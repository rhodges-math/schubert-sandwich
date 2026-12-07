import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.HomogeneousTaylor
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.PolynomialWidth
import Mathlib.Data.Nat.Choose.Bounds

/-! # Polynomial word bounds for the homogeneous Taylor shift -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem homogeneousTaylorTerm_bound {p : GaussianScaledPolynomial} {a : GaussianFraction}
    {d u v : ℕ} (hn : p.numerator.natDegree ≤ d) (hp : p.FitsPrefix (d + 1) u) (ha : a.Fits v)
    {j k : ℕ} (hj : j ≤ d) (hk : k ≤ d) :
    gaussianNumeratorNorm ((((k + j).choose j : ℕ) : GaussianNumerator) *
      p.numerator.coeff (k + j) * (⟨a.real, a.imag⟩ : GaussianNumerator) ^ k *
      ((a.denominator ^ (d - k) : ℕ) : GaussianNumerator)) ≤ 2 ^ (2 * d + u + v * d) := by
  have hc : (k + j).choose j ≤ 2 ^ (2 * d) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hcoeff : gaussianNumeratorNorm (p.numerator.coeff (k + j)) ≤ 2 ^ u := by
    by_cases h : k + j < d + 1
    · exact hp.2 _ h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Nat.zero_le _
  have hpw : gaussianNumeratorNorm ((⟨a.real, a.imag⟩ : GaussianNumerator) ^ k) ≤ 2 ^ (v * k) := by
    refine (gaussianNumeratorNorm_pow _ _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left ha.1 _
  have hD : a.denominator ^ (d - k) ≤ 2 ^ (v * (d - k)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ha.2 _
  refine (gaussianNumeratorNorm_mul _ _).trans ?_
  rw [gaussianNumeratorNorm_natCast]
  refine (Nat.mul_le_mul (gaussianNumeratorNorm_mul _ _) hD).trans ?_
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (gaussianNumeratorNorm_mul _ _) hpw)).trans ?_
  rw [gaussianNumeratorNorm_natCast]
  have H := Nat.mul_le_mul_right (2 ^ (v * (d - k)))
    (Nat.mul_le_mul_right (2 ^ (v * k)) (Nat.mul_le_mul hc hcoeff))
  simp only [← pow_add] at H
  rw [show 2 * d + u + v * k + v * (d - k) = 2 * d + u + v * d by
    rw [Nat.add_assoc (2 * d + u), ← Nat.mul_add]
    congr 2
    omega] at H
  exact H

/-- The translated coefficients and their common denominator fit polynomial width. -/
theorem fitsPrefix_taylorCommonDenominator {p : GaussianScaledPolynomial} {a : GaussianFraction}
    {d u v : ℕ} (hn : p.numerator.natDegree ≤ d) (hp : p.FitsPrefix (d + 1) u) (ha : a.Fits v) :
    (p.taylorCommonDenominator a d).FitsPrefix (d + 1) (3 * d + u + v * d) := by
  constructor
  · change p.denominator * a.denominator ^ d ≤ _
    have h := Nat.mul_le_mul hp.1 (Nat.pow_le_pow_left ha.2 d)
    rw [← pow_mul, ← pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro j hj
    rw [taylorCommonDenominator_coeff, ite_eq_left (Nat.le_of_lt_succ hj), taylorNumeratorCoeff]
    refine (gaussianNumeratorNorm_sum _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range (d + 1), 2 ^ (2 * d + u + v * d) :=
        Finset.sum_le_sum fun _ hk =>
          homogeneousTaylorTerm_bound hn hp ha (Nat.le_of_lt_succ hj) (Nat.le_of_lt_succ
            (mem_range.mp hk))
      _ = (d + 1) * 2 ^ (2 * d + u + v * d) := by simp
      _ ≤ 2 ^ d * 2 ^ (2 * d + u + v * d) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := d)))
      _ = _ := by rw [← pow_add]; congr 1; omega

end PolynomialSystems.GaussianScaledPolynomial
