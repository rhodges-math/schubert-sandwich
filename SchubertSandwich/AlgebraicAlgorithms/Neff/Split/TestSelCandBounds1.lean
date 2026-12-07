import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandBits
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorWidth

/-! # Candidate bank, bounds (part C, coefficient bounds)

The translated components, their remainder determinants and numerators, and the evaluation
numerators fit the bit budgets of `TestSelCandBits`. -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private theorem armBound_component {z : GaussianNumerator} {B : ℕ} (h : gaussianNumeratorNorm z
    ≤ 2 ^ B)
    (imag : Bool) : |PolynomialSystems.QuadraticComponents.component imag z| ≤ (2 : ℤ) ^ B := by
  unfold gaussianNumeratorNorm at h
  cases imag
  · rw [PolynomialSystems.QuadraticComponents.component_false, Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_add_right _ _).trans h
  · rw [PolynomialSystems.QuadraticComponents.component_true, Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_add_left _ _).trans h

private theorem armBound_shiftPoint {Ep Em v : ℕ} (hEp : Ep ≤ v) (hEm : Em ≤ v) :
    (shiftPoint Ep Em).Fits v := by
  constructor
  · show (0 : ℤ).natAbs + ((2 : ℤ) ^ Ep).natAbs ≤ 2 ^ v
    rw [Int.natAbs_zero, zero_add, Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by norm_num) hEp
  · exact Nat.pow_le_pow_right (by norm_num) hEm

private theorem armBound_shiftFits {rec : GaussianScaledPolynomial} {d r c w Ep Em : ℕ}
    (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w)
    (hEp : Ep ≤ r + c + d + 2) (hEm : Em ≤ r + c + d + 2) :
    (shiftRecord rec d Ep Em).FitsPrefix (d + 1) (candU1 d r c w) :=
  GaussianScaledPolynomial.fitsPrefix_taylorCommonDenominator hdeg hfit (armBound_shiftPoint
    hEp hEm)

/-- Every coefficient of the shifted integer component fits the candidate component budget. -/
theorem shiftComp_coeff_bound {rec : GaussianScaledPolynomial} {d r c w Ep Em : ℕ}
    (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w)
    (hEp : Ep ≤ r + c + d + 2) (hEm : Em ≤ r + c + d + 2) (im : Bool) (i : ℕ) :
    |(shiftComp rec d Ep Em im).coeff i| ≤ 2 ^ candU1 d r c w := by
  have hnd := shiftRecord_natDegree_le rec d Ep Em
  show |((shiftRecord rec d Ep Em).integerComponentNumerator im d).coeff i| ≤ _
  rw [GaussianScaledPolynomial.integerComponentNumerator_coeff hnd]
  by_cases hi : i < d + 1
  · exact armBound_component ((armBound_shiftFits hdeg hfit hEp hEm).2 i hi) im
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    cases im <;> simp

/-- The remainder frame determinant fits the determinant bit bound for shifted components. -/
theorem shiftComp_det_bound {rec : GaussianScaledPolynomial} {d r c w Ep Em : ℕ}
    (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w)
    (hEp : Ep ≤ r + c + d + 2) (hEm : Em ≤ r + c + d + 2) (i : ℕ) :
    |(integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true) i
      (2 * d)).det| ≤
      2 ^ candDbits d r c w := by
  have hU := shiftComp_coeff_bound hdeg hfit hEp hEm false
  have hV := shiftComp_coeff_bound hdeg hfit hEp hEm true
  have hsize : ((2 * d : ℕ) : ℤ) ≤ 2 ^ (2 * d) := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    |(integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true) i
      (2 * d)).det|
        ≤ (((2 * d : ℕ) : ℤ) * 2 ^ candU1 d r c w) ^ (2 * d) :=
      LinearProgramming.abs_int_det_le_pow _ _ (by positivity)
        (integerRemainderFrame_entry_bound i (2 * d) (candU1 d r c w) hU hV)
    _ ≤ ((2 : ℤ) ^ (2 * d) * 2 ^ candU1 d r c w) ^ (2 * d) :=
      pow_le_pow_left₀ (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by decide) _))
        (mul_le_mul_of_nonneg_right hsize (pow_nonneg (by decide) _)) _
    _ = _ := by rw [← pow_add, ← pow_mul, candDbits]

/-- Each coefficient of the integer remainder numerator fits the Cramer numerator budget. -/
theorem shiftComp_numerator_bound {rec : GaussianScaledPolynomial} {d r c w Ep Em : ℕ}
    (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w)
    (hEp : Ep ≤ r + c + d + 2) (hEm : Em ≤ r + c + d + 2) (i k : ℕ) :
    |(integerRemainderNumerator (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true) i
      (2 * d)).coeff k| ≤
      2 ^ candNbits d r c w := by
  have hnd := shiftRecord_natDegree_le rec d Ep Em
  have h1 := GaussianScaledPolynomial.integerComponentNumerator_natDegree_le hnd false
  have h2 := GaussianScaledPolynomial.integerComponentNumerator_natDegree_le hnd true
  have hs : (shiftComp rec d Ep Em false).natDegree + (shiftComp rec d Ep Em true).natDegree
    ≤ 2 * d := by
    show ((shiftRecord rec d Ep Em).integerComponentNumerator false d).natDegree +
      ((shiftRecord rec d Ep Em).integerComponentNumerator true d).natDegree ≤ 2 * d
    omega
  exact integerRemainderNumerator_bound i (2 * d) (candU1 d r c w) k hs
    (shiftComp_coeff_bound hdeg hfit hEp hEm false) (shiftComp_coeff_bound hdeg hfit hEp hEm true)

/-- Evaluating at a bounded dyadic numerator fits the candidate evaluation budget. -/
theorem evalNumer_bound {rec : GaussianScaledPolynomial} {d r c w : ℕ}
    (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w) {x : ℤ}
    (hx : |x| ≤ 2 ^ (r + c + 3)) :
    |evalNumer rec d c x| ≤ 2 ^ candU2 d r c w := by
  have ha : (centerFraction c x).Fits (r + c + 3) := by
    constructor
    · show x.natAbs + (0 : ℤ).natAbs ≤ 2 ^ (r + c + 3)
      rw [Int.natAbs_zero, add_zero]
      rw [Int.abs_eq_natAbs] at hx
      exact_mod_cast hx
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT := GaussianScaledPolynomial.fitsPrefix_taylorCommonDenominator hdeg hfit ha
  have h := armBound_component (hT.2 0 (by omega)) false
  rw [PolynomialSystems.QuadraticComponents.component_false] at h
  exact h

end RelativizedClasses
