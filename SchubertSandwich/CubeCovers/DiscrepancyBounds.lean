import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The common three-case discrepancy width

Square roots occur only in these real estimates. The interval endpoints and all choices
remain rational. Each case is bounded by a dimension-polynomial constant times `h * √h`.
-/

namespace CubeCovers

/-- A common real upper bound for all three discrepancy pivot widths. -/
noncomputable def discrepancyWidthBound (d : ℕ) (K h : ℝ) : ℝ :=
  8 * d * (K + 1) ^ 2 * h * Real.sqrt h

/-- On the unit interval, the square root is at least the original nonnegative number. -/
theorem discrepancy_le_sqrt {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) : h ≤ Real.sqrt h := by
  have hs := Real.sqrt_nonneg h
  have hs1 : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh1
  nlinarith [Real.sq_sqrt hh]

/-- Full-side conditioning bounds the inverse error allowance by one sixteenth of the side. -/
theorem discrepancy_inverse_error_le {a δ K h : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hh : 0 ≤ h) (hc : a * (δ + K * h) ≤ 1 / 4) :
    a * (K * h ^ 2 / 4) ≤ h / 16 := by
  have hlinear : a * (K * h) ≤ 1 / 4 := by nlinarith [mul_nonneg ha hδ]
  have hm := mul_le_mul_of_nonneg_right hlinear (show 0 ≤ h / 4 by positivity)
  nlinarith

/-- The bad-case row tolerance is at most four dimension times the quadratic error scale. -/
theorem discrepancy_bad_tolerance_le (d : ℕ) {K h δ v s : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hδ : δ ≤ K * h ^ 2 / 32)
    (hv : v ≤ d) (hs : s ≤ 4 * d * (δ + K * h)) :
    h / 2 * s + (K * h ^ 2 / 4) * v ≤ 4 * d * K * h ^ 2 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hh3 : h ^ 3 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
  calc
    _ ≤ h / 2 * (4 * d * (δ + K * h)) + (K * h ^ 2 / 4) * d := by gcongr
    _ = 2 * d * h * δ + (9 / 4 : ℝ) * d * K * h ^ 2 := by ring
    _ ≤ 2 * d * h * (K * h ^ 2 / 32) + (9 / 4 : ℝ) * d * K * h ^ 2 := by gcongr
    _ = (d * K / 16) * h ^ 3 + (9 / 4 : ℝ) * d * K * h ^ 2 := by ring
    _ ≤ (d * K / 16) * h ^ 2 + (9 / 4 : ℝ) * d * K * h ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hd hK) (sq_nonneg h)]

/-- The bad-case width fits the common square-root scale. -/
theorem discrepancy_bad_width_le (d : ℕ) {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    8 * d * K * h ^ 2 ≤ discrepancyWidthBound d K h := by
  have hhS := discrepancy_le_sqrt hh hh1
  have hKM : K ≤ (K + 1) ^ 2 := by nlinarith [sq_nonneg K]
  unfold discrepancyWidthBound
  calc
    _ = 8 * d * K * h * h := by ring
    _ ≤ 8 * d * (K + 1) ^ 2 * h * Real.sqrt h := by gcongr

private theorem mul_sqrt_sq (a h : ℝ) (hh : 0 ≤ h) :
    (a * Real.sqrt h) ^ 2 = a ^ 2 * h := by rw [mul_pow, Real.sq_sqrt hh]

private theorem mul_side_sq (a h : ℝ) (hh : 0 ≤ h) :
    a * h ^ 2 = (a * Real.sqrt h) * (h * Real.sqrt h) := by
  calc
    _ = a * h * (Real.sqrt h * Real.sqrt h) := by rw [Real.mul_self_sqrt hh]; ring
    _ = _ := by ring

/-- The narrow signed-row case has the common width when `a² h ≤ 1`. -/
theorem discrepancy_small_width_le (d : ℕ) {a K h : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hh : 0 ≤ h) (hsmall : a ^ 2 * h ≤ 1) :
    3 * a * (K * h ^ 2 / 4) * d * (K + 1) ≤ discrepancyWidthBound d K h := by
  have haq : a * Real.sqrt h ≤ 1 := by
    have hnonneg := mul_nonneg ha (Real.sqrt_nonneg h)
    nlinarith [mul_sqrt_sq a h hh]
  have hah : a * h ^ 2 ≤ h * Real.sqrt h := by
    rw [mul_side_sq a h hh]
    exact (mul_le_mul_of_nonneg_right haq (mul_nonneg hh (Real.sqrt_nonneg h))).trans_eq
      (one_mul _)
  have hcoeff : (3 / 4 : ℝ) * K * (K + 1) ≤ 8 * (K + 1) ^ 2 := by
    nlinarith [sq_nonneg K]
  unfold discrepancyWidthBound
  calc
    _ = (d * ((3 / 4 : ℝ) * K * (K + 1))) * (a * h ^ 2) := by ring
    _ ≤ (d * (8 * (K + 1) ^ 2)) * (h * Real.sqrt h) := by gcongr
    _ = _ := by ring

/-- The full maximal-row case has the common width when `a² h > 1`. -/
theorem discrepancy_large_width_le (d : ℕ) {a K h : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hlarge : 1 < a ^ 2 * h) :
    2 * d * (h / 2 / a + K * h ^ 2 / 4) ≤ discrepancyWidthBound d K h := by
  have haq : 1 ≤ a * Real.sqrt h := by
    have hnonneg := mul_nonneg ha.le (Real.sqrt_nonneg h)
    nlinarith [mul_sqrt_sq a h hh]
  have hinv : 1 / a ≤ Real.sqrt h := (div_le_iff₀ ha).2 (by nlinarith)
  have hhS := discrepancy_le_sqrt hh hh1
  have hh2 : h ^ 2 ≤ h * Real.sqrt h := by nlinarith
  have hcoeff : 1 + K / 2 ≤ 8 * (K + 1) ^ 2 := by nlinarith [sq_nonneg K]
  unfold discrepancyWidthBound
  calc
    _ = 2 * d * (h / 2 * (1 / a) + K / 4 * h ^ 2) := by ring
    _ ≤ 2 * d * (h / 2 * Real.sqrt h + K / 4 * (h * Real.sqrt h)) := by gcongr
    _ = (d * (1 + K / 2)) * (h * Real.sqrt h) := by ring
    _ ≤ (d * (8 * (K + 1) ^ 2)) * (h * Real.sqrt h) := by gcongr
    _ = _ := by ring

end CubeCovers
