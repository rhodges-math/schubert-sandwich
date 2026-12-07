import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ScaledPolynomials
import Mathlib.Data.Finset.NatAntidiagonal

/-! # Uniform signed-word bounds for truncated Gaussian powers -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

/-- Sum of the two component magnitudes of an integral Gaussian word. -/
def gaussianNumeratorNorm (z : GaussianNumerator) : ℕ := z.re.natAbs + z.im.natAbs

/-- Component magnitudes obey the triangle inequality. -/
theorem gaussianNumeratorNorm_add (u v : GaussianNumerator) :
    gaussianNumeratorNorm (u + v) ≤ gaussianNumeratorNorm u + gaussianNumeratorNorm v := by
  have h := Nat.add_le_add (Int.natAbs_add_le u.re v.re) (Int.natAbs_add_le u.im v.im)
  unfold gaussianNumeratorNorm
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  omega

/-- The component magnitude sum is submultiplicative. -/
theorem gaussianNumeratorNorm_mul (u v : GaussianNumerator) :
    gaussianNumeratorNorm (u * v) ≤ gaussianNumeratorNorm u * gaussianNumeratorNorm v := by
  have hre : (u * v).re = u.re * v.re - u.im * v.im := by
    simp only [QuadraticAlgebra.re_mul]
    ring
  have him : (u * v).im = u.re * v.im + u.im * v.re := by
    simp only [QuadraticAlgebra.im_mul]
    ring
  unfold gaussianNumeratorNorm
  rw [hre, him]
  calc
    _ ≤ (u.re.natAbs * v.re.natAbs + u.im.natAbs * v.im.natAbs) +
          (u.re.natAbs * v.im.natAbs + u.im.natAbs * v.re.natAbs) := by
      exact Nat.add_le_add (by simpa only [Int.natAbs_mul] using
        (Int.natAbs_sub_le (u.re * v.re) (u.im * v.im)))
        (by simpa only [Int.natAbs_mul] using
          (Int.natAbs_add_le (u.re * v.im) (u.im * v.re)))
    _ = _ := by ring

/-- Bound each coordinate by the sum of its summands' magnitudes. -/
theorem gaussianNumeratorNorm_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianNumerator) :
    gaussianNumeratorNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gaussianNumeratorNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (gaussianNumeratorNorm_add _ _).trans (Nat.add_le_add_left ih _)

/-- A nonnegative scalar is encoded as its own component magnitude. -/
theorem gaussianNumeratorNorm_natCast (n : ℕ) :
    gaussianNumeratorNorm (n : GaussianNumerator) = n := by
  simp only [gaussianNumeratorNorm, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
    Int.natAbs_natCast, Int.natAbs_zero, add_zero]

/-- A power adds the magnitude exponents of its factors. -/
theorem gaussianNumeratorNorm_pow (z : GaussianNumerator) (k : ℕ) :
    gaussianNumeratorNorm (z ^ k) ≤ gaussianNumeratorNorm z ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    decide
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (gaussianNumeratorNorm_mul _ _).trans (Nat.mul_le_mul_right _ ih)

namespace GaussianScaledPolynomial

/-- Only the coefficients retained by the convolution need width bounds. -/
def FitsPrefix (p : GaussianScaledPolynomial) (count width : ℕ) : Prop :=
  p.denominator ≤ 2 ^ width ∧
    ∀ i < count, gaussianNumeratorNorm (p.numerator.coeff i) ≤ 2 ^ width

/-- Widen the words without changing their contents. -/
theorem fitsPrefix_mono {p : GaussianScaledPolynomial} {count width larger : ℕ}
    (h : p.FitsPrefix count width) (he : width ≤ larger) :
    p.FitsPrefix count larger := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) he
  exact ⟨h.1.trans hh, fun i hi => (h.2 i hi).trans hh⟩

/-- A truncated convolution adds bit widths and enough room for the sum. -/
theorem fitsPrefix_mul {p q : GaussianScaledPolynomial} {count u v : ℕ}
    (hp : p.FitsPrefix count u) (hq : q.FitsPrefix count v) :
    (p.mul q).FitsPrefix count (u + v + count) := by
  constructor
  · change p.denominator * q.denominator ≤ _
    have h := Nat.mul_le_mul hp.1 hq.1
    rw [← Nat.pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  · intro i hi
    change gaussianNumeratorNorm ((p.numerator * q.numerator).coeff i) ≤ _
    rw [Polynomial.coeff_mul]
    refine (gaussianNumeratorNorm_sum _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ antidiagonal i, 2 ^ (u + v) := by
        apply Finset.sum_le_sum
        intro j hj
        have he := Finset.mem_antidiagonal.mp hj
        rw [Nat.pow_add]
        exact (gaussianNumeratorNorm_mul _ _).trans
          (Nat.mul_le_mul (hp.2 _ (by omega)) (hq.2 _ (by omega)))
      _ = (i + 1) * 2 ^ (u + v) := by simp
      _ ≤ _ := by
        rw [pow_add (2 : ℕ) (u + v) count, Nat.mul_comm (2 ^ (u + v))]
        apply Nat.mul_le_mul_right
        exact (Nat.succ_le_of_lt hi).trans (Nat.lt_two_pow_self (n := count)).le

/-- Truncated powers use word width linear in the exponent. -/
theorem fitsPrefix_pow {p : GaussianScaledPolynomial} {count width : ℕ}
    (hp : p.FitsPrefix count width) (k : ℕ) :
    (p.pow k).FitsPrefix count ((width + count) * k) := by
  induction k with
  | zero =>
    refine ⟨by simp [pow], fun i _ => ?_⟩
    by_cases h : i = 0
    · subst i
      change gaussianNumeratorNorm ((p.numerator ^ 0).coeff 0) ≤ _
      simp only [pow_zero, coeff_one_zero, mul_zero]
      rfl
    · change gaussianNumeratorNorm ((p.numerator ^ 0).coeff i) ≤ _
      rw [pow_zero, coeff_one, ite_eq_right h]
      simp [gaussianNumeratorNorm, mul_zero]
  | succ k ih =>
    have he : (p.pow k).mul p = p.pow (k + 1) := by
      cases p
      simp [pow, mul, pow_succ]
    have h := fitsPrefix_mul ih hp
    rw [he, show (width + count) * k + width + count = (width + count) * (k + 1) by ring] at h
    exact h

end GaussianScaledPolynomial

end PolynomialSystems
