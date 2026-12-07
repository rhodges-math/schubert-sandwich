import SchubertSandwich.RationalRotations.Block
import Mathlib.Order.Monotone.Basic

/-! # Recovering a disk parameter from its first-column ratio

On the open disk the first diagonal entry is nonzero. The modulus of the
column ratio is the strictly increasing function `2*r/(1-r^2)`.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations

/-- The lower-to-upper first-column ratio of the two-dimensional disk rotation. -/
def diskColumnRatio (z : ℂ) : ℂ := rotationBlock z 1 0 / rotationBlock z 0 0

/-- Cancellation of the positive rotation denominator gives the affine column ratio. -/
theorem diskColumnRatio_eq (z : ℂ) :
    diskColumnRatio z = 2 * z / ((1 - Complex.normSq z : ℝ) : ℂ) := by
  have hden : (rotationDenom z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rotationDenom_pos z).ne'
  change (2 * z / (rotationDenom z : ℂ)) /
    (((1 - Complex.normSq z) / rotationDenom z : ℝ) : ℂ) = _
  rw [Complex.ofReal_div]
  exact div_div_div_cancel_right₀ hden _ _

/-- The modulus of the affine first-column ratio determines its radius. -/
theorem norm_diskColumnRatio {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskColumnRatio z‖ = 2 * ‖z‖ / (1 - ‖z‖ ^ 2) := by
  have hd : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [diskColumnRatio_eq, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd, Complex.normSq_eq_norm_sq]
  norm_num

/-- The radial modulus of the column ratio is strictly increasing between zero and one. -/
theorem strictMonoOn_diskRatioRadius :
    StrictMonoOn (fun r : ℝ => 2 * r / (1 - r ^ 2)) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hxden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hyden : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  rw [div_lt_div_iff₀ hxden hyden]
  have hpos : 0 < (y - x) * (1 + x * y) :=
    mul_pos (sub_pos.mpr hxy) (by nlinarith [mul_pos hx.1 hy.1])
  nlinarith

/-- Equal first-column ratios determine every nonzero parameter in the open disk. -/
theorem diskColumnRatio_injective :
    Set.InjOn diskColumnRatio {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1} := by
  intro z hz w hw heq
  have hn : ‖z‖ = ‖w‖ :=
    strictMonoOn_diskRatioRadius.injOn
      ⟨norm_pos_iff.mpr hz.1, hz.2⟩ ⟨norm_pos_iff.mpr hw.1, hw.2⟩ (by
        rw [← norm_diskColumnRatio hz.2, ← norm_diskColumnRatio hw.2, heq])
  have hs : Complex.normSq z = Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  have hd : 0 < 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w, hw.2]
  have hc : (((1 - Complex.normSq w : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hd.ne'
  rw [diskColumnRatio_eq, diskColumnRatio_eq, hs] at heq
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  exact (div_left_inj' hc).mp heq

end CompactIncidence
