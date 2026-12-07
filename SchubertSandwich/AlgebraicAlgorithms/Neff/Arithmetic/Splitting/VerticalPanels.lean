
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Triangle
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Partition

/-! # Uniform Taylor panels on the distant vertical side -/

namespace PolynomialSystems

open Complex Set

/-- A uniform parameter grid on the unit interval. -/
noncomputable def uniformContourParameter (count index : ℕ) : ℝ :=
  (index : ℝ) / count

/-- A nonempty uniform grid partitions the whole segment. -/
theorem uniformContourParameter_spec {count : ℕ} (hcount : 0 < count) :
    uniformContourParameter count 0 = 0 ∧ uniformContourParameter count count = 1 ∧
      (∀ i ≤ count, uniformContourParameter count i ∈ Icc 0 1) ∧
      ∀ i, uniformContourParameter count i < uniformContourParameter count (i + 1) := by
  have hc : 0 < (count : ℝ) := by exact_mod_cast hcount
  refine ⟨by simp [uniformContourParameter], by simp [uniformContourParameter, hc.ne'], ?_, ?_⟩
  · intro i hi
    exact ⟨by unfold uniformContourParameter; positivity,
      (div_le_one hc).mpr (by exact_mod_cast hi)⟩
  · intro i
    apply div_lt_div_of_pos_right _ hc
    exact_mod_cast (Nat.lt_succ_self i)

/-- All panels on a uniform grid have exactly the same length. -/
theorem uniformContourPanel_length (a b : ℂ) {count : ℕ} (hcount : 0 < count) (i : ℕ) :
    ‖contourPoint a b (uniformContourParameter count (i + 1)) -
      contourPoint a b (uniformContourParameter count i)‖ = ‖b - a‖ / count := by
  have hc : 0 < (count : ℝ) := by exact_mod_cast hcount
  have he : contourPoint a b (uniformContourParameter count (i + 1)) -
      contourPoint a b (uniformContourParameter count i) = (↑(1 / (count : ℝ)) : ℂ) * (b - a) := by
    simp only [contourPoint, uniformContourParameter, Nat.cast_add, Nat.cast_one,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
  ring

/-- The vertical edge has length twice its half-height. -/
theorem splittingVertical_length (right : Bool) (x : ℝ) {R γ : ℝ} (hR : 0 ≤ R) (hγ : 0 ≤ γ) :
    let T := neffSplitTriangle right x R γ
    ‖T.third - T.second‖ = 2 * R * γ := by
  let T := neffSplitTriangle right x R γ
  have hmul : 0 ≤ 2 * R * γ := by positivity
  change ‖T.third - T.second‖ = _
  cases right
  · have h : T.third - T.second = (↑(-(2 * R * γ)) : ℂ) * Complex.I := by
      apply Complex.ext <;>
        simp [T, neffSplitTriangle, neffSplitDirection, Complex.mul_re, Complex.mul_im]
      ring
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hmul]
  · have h : T.third - T.second = (↑(2 * R * γ) : ℂ) * Complex.I := by
      apply Complex.ext <;>
        simp [T, neffSplitTriangle, neffSplitDirection, Complex.mul_re, Complex.mul_im]
      ring
    rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hmul]

/-- Sixteen uniform panels on the vertical segment keep each panel within a
quarter of the distance from its start to every root in the smaller radius cap. -/
theorem neffVerticalPanels_quarterDistance (right : Bool) {x R γ cap : ℝ}
    (hR : 0 < R) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hx : |x| ≤ cap) (hcap : 4 * cap ≤ R)
    {root : ℂ} (hroot : |root.re| ≤ cap) (i : ℕ) :
    let T := neffSplitTriangle right x R γ
    let start := contourPoint T.second T.third (uniformContourParameter 16 i)
    let stop := contourPoint T.second T.third (uniformContourParameter 16 (i + 1))
    4 * ‖stop - start‖ ≤ ‖start - root‖ := by
  let T := neffSplitTriangle right x R γ
  let start := contourPoint T.second T.third (uniformContourParameter 16 i)
  let stop := contourPoint T.second T.third (uniformContourParameter 16 (i + 1))
  have hlen := splittingVertical_length right x hR.le hγ
  have hcoord : start.re = if right then x + R else x - R := by
    cases right <;>
      simp [start, T, neffSplitTriangle, contourPoint, neffSplitDirection,
        Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  have hsep : R / 2 ≤ |(start - root).re| := by
    have hx' := abs_le.mp hx
    have hr' := abs_le.mp hroot
    rw [Complex.sub_re, hcoord]
    cases right
    · simp only [Bool.false_eq_true, ite_false]
      exact (by linarith : R / 2 ≤ -(x - R - root.re)).trans (neg_le_abs _)
    · simp only [ite_true]
      exact (by linarith : R / 2 ≤ x + R - root.re).trans (le_abs_self _)
  change 4 * ‖stop - start‖ ≤ _
  have hs : ‖stop - start‖ = ‖T.third - T.second‖ / 16 :=
    uniformContourPanel_length _ _ (by decide) i
  rw [hs, hlen]
  refine le_trans ?_ (hsep.trans (Complex.abs_re_le_norm _))
  nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hγ₁)]

end PolynomialSystems
