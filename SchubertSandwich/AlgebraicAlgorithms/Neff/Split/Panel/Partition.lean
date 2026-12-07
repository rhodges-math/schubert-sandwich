
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourPanel

/-! # Additivity and error estimates along a subdivided side -/

namespace PolynomialSystems

open Complex Filter Finset Set Metric MeasureTheory Polynomial
open scoped Polynomial BigOperators

/-- The oriented integral over a parameter subinterval is the integral on its
endpoint segment. This includes the reverse orientation and degenerate panels. -/
theorem contourSegmentIntegral_subinterval (a b : ℂ) (f : ℂ → ℂ) (u v : ℝ) :
    contourSegmentIntegral (contourPoint a b u) (contourPoint a b v) f =
      ∫ t in u..v, f (contourPoint a b t) * (b - a) := by
  let g := fun t => f (contourPoint a b t) * (b - a)
  have hpoint (t : ℝ) : contourPoint (contourPoint a b u) (contourPoint a b v) t =
      contourPoint a b (u + (v - u) * t) := by
    simp only [contourPoint, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hdelta : contourPoint a b v - contourPoint a b u = ((v - u : ℝ) : ℂ) * (b - a) := by
    simp only [contourPoint, Complex.ofReal_sub]
    ring
  unfold contourSegmentIntegral
  simp only [hpoint, hdelta]
  have heq (t : ℝ) : f (contourPoint a b (u + (v - u) * t)) *
      (↑(v - u) * (b - a)) = (v - u) • g (u + (v - u) * t) := by
    rw [Complex.real_smul]
    dsimp [g]
    ring
  simp only [heq, intervalIntegral.integral_smul]
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
    intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) g (v - u) u

/-- Reversing a segment reverses its oriented integral. -/
theorem contourSegmentIntegral_symm (a b : ℂ) (f : ℂ → ℂ) :
    contourSegmentIntegral b a f = -contourSegmentIntegral a b f := by
  have h := contourSegmentIntegral_subinterval a b f 1 0
  rw [contourPoint_one, contourPoint_zero, intervalIntegral.integral_symm] at h
  exact h

/-- A path partition given by a bounded family of parameters has the same
integral as the original segment. -/
theorem contourSegmentIntegral_partition {a b : ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOnContourSide a b f) (n : ℕ) (t : ℕ → ℝ)
    (hzero : t 0 = 0) (hone : t n = 1) (ht : ∀ i ≤ n, t i ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ range n,
      contourSegmentIntegral (contourPoint a b (t i)) (contourPoint a b (t (i + 1))) f) =
      contourSegmentIntegral a b f := by
  simp only [contourSegmentIntegral_subinterval]
  rw [intervalIntegral.sum_integral_adjacent_intervals, hzero, hone]
  · rfl
  · intro i hi
    apply ContinuousOn.intervalIntegrable
    have hset : uIcc (t i) (t (i + 1)) ⊆ Icc (0 : ℝ) 1 :=
      uIcc_subset_Icc (ht i hi.le) (ht (i + 1) (by omega))
    rw [ContinuousOnContourSide, Set.uIcc_of_le zero_le_one] at hf
    exact (hf.mul continuousOn_const).mono hset

/-- A Taylor approximation summed over a partition of one side. -/
noncomputable def contourPanelSum (a b : ℂ) (f : ℂ → ℂ) (n degree : ℕ) (t : ℕ → ℝ) : ℂ :=
  ∑ i ∈ range n, contourSegmentIntegral (contourPoint a b (t i))
    (contourPoint a b (t (i + 1))) (contourTaylor f (contourPoint a b (t i)) degree)

/-- An ordered subdivision of an affine contour edge preserves its total length. -/
theorem contourSegment_length_partition (a b : ℂ) (n : ℕ) (t : ℕ → ℝ) (hzero : t 0 = 0)
    (hone : t n = 1) (hmono : ∀ i < n, t i ≤ t (i + 1)) :
    (∑ i ∈ range n, ‖contourPoint a b (t (i + 1)) - contourPoint a b (t i)‖) = ‖b - a‖ := by
  calc
    _ = ∑ i ∈ range n, (t (i + 1) - t i) * ‖b - a‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : contourPoint a b (t (i + 1)) - contourPoint a b (t i) =
          (↑(t (i + 1) - t i) : ℂ) * (b - a) := by
        simp only [contourPoint, Complex.ofReal_sub]
        ring
      rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hmono i (Finset.mem_range.mp hi)))]
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_range_sub, hzero, hone, sub_zero, one_mul]

end PolynomialSystems
