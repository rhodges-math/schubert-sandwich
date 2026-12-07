import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DetInterpolation
import SchubertSandwich.PolynomialSystems.Elimination.MagnitudeSubstitution

/-! # Bit bounds for sampling multivariate integer determinants -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped BigOperators

private theorem eval_natAbs_le (p : Polynomial ℤ) (x : ℤ) (S : ℕ)
    (hS : 1 ≤ S) (hx : x.natAbs ≤ S) :
    (p.eval x).natAbs ≤ intMagnitudeMeasure.polyCoefficients.weight p * S ^ p.natDegree := by
  conv_lhs => rw [p.as_sum_support, eval_finsetSum]
  rw [intMagnitudeMeasure.polyWeight_eq_sum, Finset.sum_mul]
  apply (intMagnitudeMeasure.weight_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [eval_monomial]
  change (p.coeff i * x ^ i).natAbs ≤ (p.coeff i).natAbs * S ^ p.natDegree
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) (le_natDegree_of_mem_supp
      _ hi)))

/-- Degree and coefficient bounds suffice for all consecutive univariate samples. -/
theorem univariateGridSampleAbs_le (p : Polynomial ℤ) {count width : ℕ}
    (hp : p.natDegree < count) (hCoeff : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ width)
    (i : Fin count) : |p.eval (i.val : ℤ)| ≤ (2 : ℤ) ^ (width + count + count ^ 2) := by
  have support : p.support ⊆ Finset.range count := fun j hj =>
    Finset.mem_range.mpr ((le_natDegree_of_mem_supp _ hj).trans_lt hp)
  have hWeight : intMagnitudeMeasure.polyCoefficients.weight p ≤ 2 ^ (width + count) := by
    rw [intMagnitudeMeasure.polyWeight_eq_sum]
    calc
      _ ≤ ∑ _j ∈ p.support, (2 : ℕ) ^ width := by
        apply Finset.sum_le_sum
        intro j _
        change (p.coeff j).natAbs ≤ _
        have hj := hCoeff j
        rw [← Int.natCast_natAbs] at hj
        exact_mod_cast hj
      _ = p.support.card * 2 ^ width := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ 2 ^ count * 2 ^ width :=
        Nat.mul_le_mul_right _ (((Finset.card_le_card support).trans_eq (Finset.card_range
          count)).trans
          Nat.lt_two_pow_self.le)
      _ = _ := by rw [← pow_add, Nat.add_comm]
  have hi : (i.val : ℤ).natAbs ≤ 2 ^ count := by
    rw [Int.natAbs_natCast]
    exact i.isLt.le.trans Nat.lt_two_pow_self.le
  have h := (eval_natAbs_le p (i.val : ℤ) (2 ^ count) (Nat.two_pow_pos _) hi).trans
    (Nat.mul_le_mul hWeight (Nat.pow_le_pow_right (Nat.two_pow_pos _) hp.le))
  rw [← pow_mul, ← pow_add, ← pow_two count] at h
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

/-- Radix substitution bounds the sum of absolute coefficient values by the corresponding sum for
the multivariate polynomial. -/
theorem radixPolynomial_weight_le {n : ℕ} (base : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    intMagnitudeMeasure.polyCoefficients.weight (radixPolynomial base p) ≤
      (intMagnitudeMeasure.mvCoefficients _).weight p := by
  let D := intMagnitudeMeasure
  let V := D.polyCoefficients
  have h := D.weight_ringHom_le V (radixPolynomial base) p 1 (fun r => by
    change V.weight (MvPolynomial.eval₂Hom C (fun i : Fin n => X ^ (base ^ i.val))
      (MvPolynomial.C r)) ≤ D.weight r
    rw [MvPolynomial.eval₂Hom_C, D.polyWeight_C]) le_rfl (fun i => by
    change V.weight (MvPolynomial.eval₂Hom C (fun i : Fin n => X ^ (base ^ i.val))
      (MvPolynomial.X i)) ≤ 1
    rw [MvPolynomial.eval₂Hom_X']
    exact (V.weight_pow_le _ _).trans (by rw [D.polyWeight_X, one_pow]))
  simpa only [one_pow, Nat.mul_one] using h

/-- At consecutive integer grid points, the sample bit count is bounded by
the coefficient exponent plus the square of the count. -/
theorem radixGridSampleAbs_le {n v : ℕ} (base : ℕ) (hb : 1 < base)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin v) ℤ)) (hd : A.det.totalDegree < base)
    (W : ℕ) (hW : (intMagnitudeMeasure.mvCoefficients _).weight A.det ≤ 2 ^ W)
    (i : Fin (base ^ v)) :
    |(radixMatrixSample base A (i.val : ℤ)).det| ≤ (2 : ℤ) ^ (W + (base ^ v) ^ 2) := by
  let count := base ^ v
  let p := radixPolynomial base A.det
  have hp := natDegree_radixPolynomial_lt base hb A.det hd
  have hN : i.val ≤ 2 ^ count := i.isLt.le.trans Nat.lt_two_pow_self.le
  have hSample := eval_natAbs_le p (i.val : ℤ) (2 ^ count)
    (Nat.one_le_of_lt (Nat.two_pow_pos _)) (by simpa only [Int.natAbs_natCast] using hN)
  have hPower : (2 ^ count) ^ p.natDegree ≤ 2 ^ (count ^ 2) := by
    rw [← pow_mul, pow_two count]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hp.le)
  rw [radixMatrixSample_det, ← Int.natCast_natAbs]
  have h := hSample.trans (Nat.mul_le_mul ((radixPolynomial_weight_le base A.det).trans hW) hPower)
  rw [← pow_add] at h
  exact_mod_cast h

end PolynomialSystems
