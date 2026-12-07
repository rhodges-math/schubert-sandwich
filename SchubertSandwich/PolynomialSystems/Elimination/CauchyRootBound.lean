import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! # The rational endpoints in the univariate sampling step

The polynomial coefficient bound gives two explicit points beyond all
real roots. The strict bound follows by summing a geometric progression.
-/

namespace PolynomialSystems

open Finset Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def ratioSet (p : Polynomial K) : Finset K :=
  insert 0 ((range p.natDegree).image fun i => |p.coeff i / p.leadingCoeff|)

private def maxCoefficientRatio (p : Polynomial K) : K :=
  (ratioSet p).max' ⟨0, by simp [ratioSet]⟩

/-- The Cauchy root bound formed from the coefficient ratios. -/
def cauchyRootBound (p : Polynomial K) : K := 1 + maxCoefficientRatio p

/-- The running maximum of zero and the lower coefficient ratios describes
the same root bound. -/
theorem cauchyRootBound_eq_of_max_ratio (p : Polynomial K) {b : K}
    (hzero : 0 ≤ b) (hmax : ∀ i < p.natDegree, |p.coeff i / p.leadingCoeff| ≤ b)
    (hattain : b = 0 ∨ ∃ i < p.natDegree, b = |p.coeff i / p.leadingCoeff|) :
    cauchyRootBound p = 1 + b := by
  unfold cauchyRootBound
  congr 1
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hzero
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hmax i (Finset.mem_range.mp hi)
  · apply Finset.le_max'
    rcases hattain with rfl | ⟨i, hi, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))

private theorem abs_coeff_le_mul_maxCoefficientRatio {p : Polynomial K} (hp : p ≠ 0)
    {i : ℕ} (hi : i < p.natDegree) : |p.coeff i| ≤ |p.leadingCoeff| * maxCoefficientRatio p := by
  have h : |p.coeff i / p.leadingCoeff| ≤ maxCoefficientRatio p :=
    Finset.le_max' _ _ (by exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (mem_range.mpr hi)))
  rw [abs_div, div_le_iff₀ (abs_pos.mpr (leadingCoeff_ne_zero.mpr hp))] at h
  simpa only [mul_comm] using h

/-- Every root of a nonzero polynomial is strictly inside its Cauchy bounds. -/
theorem abs_lt_cauchyRootBound_of_isRoot {p : Polynomial K} (hp : p ≠ 0) {x : K}
    (hx : p.IsRoot x) : |x| < cauchyRootBound p := by
  by_contra h
  have hb : maxCoefficientRatio p ≤ |x| - 1 := by
    have hs := le_of_not_gt h
    linarith [show cauchyRootBound p = 1 + maxCoefficientRatio p from rfl]
  let n := p.natDegree
  have heval := hx.eq_zero
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree] at heval
  have hlead : p.leadingCoeff * x ^ n = -(∑ i ∈ range n, p.coeff i * x ^ i) := by
    linarith
  have h1 : |p.leadingCoeff| * |x| ^ n ≤ ∑ i ∈ range n, |p.coeff i| * |x| ^ i := by
    rw [← abs_pow, ← abs_mul, hlead, abs_neg]
    simpa only [abs_mul, abs_pow] using
      Finset.abs_sum_le_sum_abs (fun i => p.coeff i * x ^ i) (range n)
  have h2 : (∑ i ∈ range n, |p.coeff i| * |x| ^ i) ≤
      |p.leadingCoeff| * ((|x| - 1) * ∑ i ∈ range n, |x| ^ i) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
    exact (abs_coeff_le_mul_maxCoefficientRatio hp (mem_range.mp hi)).trans
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  have h3 := h1.trans h2
  rw [mul_comm (|x| - 1), geom_sum_mul] at h3
  have h4 := le_of_mul_le_mul_left h3 (abs_pos.mpr (leadingCoeff_ne_zero.mpr hp))
  linarith

end PolynomialSystems
