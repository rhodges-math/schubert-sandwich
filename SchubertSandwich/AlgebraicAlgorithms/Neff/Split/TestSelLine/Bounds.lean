import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Math
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorWidth

/-! # Tests selection, line gadgets: coefficient widths of the integer side pair -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

namespace GaussianScaledPolynomial

/-- The identity polynomial record fits every coefficient prefix with width zero. -/
theorem fitsPrefix_X (count : ℕ) :
    (⟨X, 1, Nat.one_pos⟩ : GaussianScaledPolynomial).FitsPrefix count 0 := by
  refine ⟨le_rfl, fun i _ => ?_⟩
  change gaussianNumeratorNorm ((X : GaussianNumerator[X]).coeff i) ≤ _
  rw [coeff_X]
  split
  · simp [gaussianNumeratorNorm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · simp [gaussianNumeratorNorm]

/-- Width of the affine side parameterization. -/
theorem fitsPrefix_affinePolynomial {a b : GaussianFraction} {e : ℕ} (ha : a.Fits e) (hb : b.Fits e)
    (count : ℕ) :
    (affinePolynomial a (b.add a.neg)).FitsPrefix count (3 * e + count + 2) := by
  have hn : a.neg.Fits e := by
    simpa only [GaussianFraction.Fits, GaussianFraction.neg, Int.natAbs_neg] using ha
  have hd : (b.add a.neg).Fits (e + e + 1) := GaussianFraction.fits_add hb hn
  have hm := fitsPrefix_mul (fitsPrefix_constant hd count) (fitsPrefix_X count)
  have h := fitsPrefix_add (fitsPrefix_constant ha count) hm
  refine fitsPrefix_mono h (by omega)

/-- Coefficient width of the homogeneous composition with a prefix-fitting inner polynomial. -/
theorem homogeneousCompose_coeff_norm {p A : GaussianScaledPolynomial} {degree u v : ℕ}
    (hp : p.FitsPrefix (degree + 1) u) (hA : A.FitsPrefix (degree + 1) v) {j : ℕ}
    (hj : j ≤ degree) :
    gaussianNumeratorNorm ((homogeneousCompose p A degree).numerator.coeff j) ≤
      2 ^ (u + (v + degree + 1) * degree + degree) := by
  change gaussianNumeratorNorm ((∑ i ∈ range (degree + 1), C (p.numerator.coeff i) *
    A.numerator ^ i * C ((A.denominator ^ (degree - i) : ℕ) : GaussianNumerator)).coeff j) ≤ _
  rw [finsetSum_coeff]
  refine (gaussianNumeratorNorm_sum _ _).trans ?_
  have hterm : ∀ i ∈ range (degree + 1), gaussianNumeratorNorm ((C (p.numerator.coeff i) *
      A.numerator ^ i * C ((A.denominator ^ (degree - i) : ℕ) : GaussianNumerator)).coeff j) ≤
      2 ^ (u + (v + degree + 1) * degree) := by
    intro i hi
    have hi' : i ≤ degree := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [coeff_mul_C, coeff_C_mul]
    refine (gaussianNumeratorNorm_mul _ _).trans ?_
    rw [gaussianNumeratorNorm_natCast]
    have hpow := (fitsPrefix_pow hA i).2 j (Nat.lt_succ_of_le hj)
    change gaussianNumeratorNorm ((A.numerator ^ i).coeff j) ≤ _ at hpow
    have h1 := Nat.mul_le_mul ((gaussianNumeratorNorm_mul _ _).trans
      (Nat.mul_le_mul (hp.2 i (mem_range.mp hi)) hpow))
      (Nat.pow_le_pow_left hA.1 (degree - i))
    refine h1.trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have e1 : (v + (degree + 1)) * i + v * (degree - i) ≤ (v + degree + 1) * degree := by
      have hvi : v * i + v * (degree - i) = v * degree := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hi']
      have : (v + (degree + 1)) * i + v * (degree - i) = v * degree + (degree + 1) * i := by
        rw [Nat.add_mul]
        omega
      rw [this]
      nlinarith
    omega
  calc
    _ ≤ ∑ _ ∈ range (degree + 1), 2 ^ (u + (v + degree + 1) * degree) := Finset.sum_le_sum hterm
    _ = (degree + 1) * 2 ^ (u + (v + degree + 1) * degree) := by simp
    _ ≤ 2 ^ degree * 2 ^ (u + (v + degree + 1) * degree) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by rw [← pow_add]; congr 1; omega

end GaussianScaledPolynomial

open GaussianScaledPolynomial

/-- The coefficient width of the integer side pair. -/
def lineCoeffBits (degree pBits endBits : ℕ) : ℕ :=
  pBits + (3 * endBits + 2 * degree + 5) * degree

/-- Both integer line components fit the same coefficient bound from the inputs and endpoints. -/
theorem integerContourLine_component_bound {p : GaussianScaledPolynomial} {degree pBits endBits : ℕ}
    (hpf : p.FitsPrefix (degree + 1) pBits)
    {a b : GaussianFraction} (ha : a.Fits endBits) (hb : b.Fits endBits) (imag : Bool) (j : ℕ) :
    |((integerContourLine p a b degree).integerComponentNumerator imag degree).coeff j| ≤
      (2 : ℤ) ^ lineCoeffBits degree pBits endBits := by
  have hL := integerContourLine_degree (p := p) a b degree
  rw [integerComponentNumerator_coeff hL]
  have hnorm : gaussianNumeratorNorm ((integerContourLine p a b degree).numerator.coeff j) ≤
      2 ^ lineCoeffBits degree pBits endBits := by
    by_cases hj : j ≤ degree
    · have h := homogeneousCompose_coeff_norm hpf
        (fitsPrefix_affinePolynomial ha hb (degree + 1)) hj
      refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
      unfold lineCoeffBits
      have : (3 * endBits + (degree + 1) + 2 + degree + 1) * degree + degree ≤
          (3 * endBits + 2 * degree + 5) * degree := by nlinarith
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [gaussianNumeratorNorm]
  have hc : |PolynomialSystems.QuadraticComponents.component imag ((integerContourLine p a b
    degree).numerator.coeff j)| ≤
      (gaussianNumeratorNorm ((integerContourLine p a b degree).numerator.coeff j) : ℤ) := by
    unfold gaussianNumeratorNorm
    cases imag
    · rw [PolynomialSystems.QuadraticComponents.component_false]
      push_cast
      have := abs_nonneg (((integerContourLine p a b degree).numerator.coeff j).im)
      linarith
    · rw [PolynomialSystems.QuadraticComponents.component_true]
      push_cast
      have := abs_nonneg (((integerContourLine p a b degree).numerator.coeff j).re)
      linarith
  exact hc.trans (by exact_mod_cast hnorm)

end PolynomialSystems
