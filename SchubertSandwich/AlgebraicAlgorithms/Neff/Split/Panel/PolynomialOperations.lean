import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.FractionPanel
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorWidth

/-! # Width propagation in the Taylor jet's coefficient frame -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial
open scoped Polynomial

/-- Degree padding contributes exactly zero at additional coefficient addresses. -/
theorem fitsPrefix_extend {p : GaussianScaledPolynomial} {count width : ℕ}
    (hdegree : p.numerator.natDegree < count) (hp : p.FitsPrefix count width) (larger : ℕ) :
    p.FitsPrefix larger width := by
  refine ⟨hp.1, fun i _ => ?_⟩
  by_cases hi : i < count
  · exact hp.2 i hi
  · rw [coeff_eq_zero_of_natDegree_lt (hdegree.trans_le (Nat.le_of_not_gt hi))]
    exact Nat.zero_le _

/-- A coefficient is a fraction with the same reserved word width. -/
theorem fits_readCoeff {p : GaussianScaledPolynomial} {count width i : ℕ}
    (hp : p.FitsPrefix count width) (hi : i < count) :
    (p.readCoeff i).Fits width :=
  ⟨hp.2 i hi, hp.1⟩

/-- A constant fits all of the unused coefficient slots in the same width. -/
theorem fitsPrefix_constant {a : GaussianFraction} {width : ℕ} (ha : a.Fits width) (count : ℕ) :
    (constant a).FitsPrefix count width := by
  refine ⟨ha.2, fun i _ => ?_⟩
  change gaussianNumeratorNorm ((C (⟨a.real, a.imag⟩ : GaussianNumerator)).coeff i) ≤ _
  by_cases h : i = 0
  · rw [h, coeff_C_zero]
    exact ha.1
  · rw [coeff_C_of_ne_zero h]
    exact Nat.zero_le _

/-- The numerator words of a negated polynomial keep the same magnitude. -/
theorem fitsPrefix_neg {p : GaussianScaledPolynomial} {count width : ℕ}
    (hp : p.FitsPrefix count width) : p.neg.FitsPrefix count width := by
  refine ⟨hp.1, fun i hi => ?_⟩
  change gaussianNumeratorNorm ((-p.numerator).coeff i) ≤ _
  rw [coeff_neg]
  simpa only [gaussianNumeratorNorm, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
    Int.natAbs_neg]
    using hp.2 i hi

/-- Scaling and adding numerator words costs at most one additional bit. -/
theorem fitsPrefix_add {p q : GaussianScaledPolynomial} {count u v : ℕ}
    (hp : p.FitsPrefix count u) (hq : q.FitsPrefix count v) :
    (p.add q).FitsPrefix count (u + v + 1) := by
  constructor
  · change p.denominator * q.denominator ≤ _
    have h := Nat.mul_le_mul hp.1 hq.1
    rw [← pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · intro i hi
    change gaussianNumeratorNorm ((C (q.denominator : GaussianNumerator) * p.numerator +
      C (p.denominator : GaussianNumerator) * q.numerator).coeff i) ≤ _
    rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine ((gaussianNumeratorNorm_add _ _).trans (Nat.add_le_add
      (gaussianNumeratorNorm_mul _ _) (gaussianNumeratorNorm_mul _ _))).trans ?_
    rw [gaussianNumeratorNorm_natCast, gaussianNumeratorNorm_natCast, pow_succ, pow_add,
      Nat.mul_two]
    exact Nat.add_le_add (by simpa only [Nat.mul_comm] using Nat.mul_le_mul hq.1 (hp.2 i hi))
      (Nat.mul_le_mul hp.1 (hq.2 i hi))

/-- The finite Taylor representation does not extend past its allocated degree. -/
theorem taylorCommonDenominator_natDegree_le (p : GaussianScaledPolynomial) (a : GaussianFraction)
    (degree : ℕ) : (p.taylorCommonDenominator a degree).numerator.natDegree ≤ degree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [taylorCommonDenominator_coeff, ite_eq_right (Nat.not_le_of_gt hi)]

end PolynomialSystems.GaussianScaledPolynomial
