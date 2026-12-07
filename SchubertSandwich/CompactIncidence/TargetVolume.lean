import SchubertSandwich.CompactIncidence.TargetBox
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Volume and dyadic size of the target box

The coordinate Lebesgue volume is exactly a power of its side length. Its reciprocal
is a power of two whose exponent is bounded explicitly by a quadratic times a ceiling log.
-/

namespace CompactIncidence

open MeasureTheory
open scoped Classical

/-- Coordinate Lebesgue volume of the target box. -/
theorem volume_targetBox (n : ℕ) :
    volume (targetBox n) = ENNReal.ofReal ((2 * beta n) ^ (2 * (n * n))) := by
  unfold targetBox
  rw [Real.volume_pi_Ioo]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (mul_pos (by norm_num) (beta_pos n)).le]

/-- Real-valued target volume is exactly the side-length power. -/
theorem volume_real_targetBox (n : ℕ) :
    volume.real (targetBox n) = (2 * beta n) ^ (2 * (n * n)) := by
  rw [Measure.real, volume_targetBox,
    ENNReal.toReal_ofReal (pow_pos (mul_pos (by norm_num) (beta_pos n)) _).le]

/-- At positive matrix size, one side length is exactly an inverse power of two. -/
theorem target_side_length_dyadic {n : ℕ} (hn : 0 < n) :
    2 * beta n = ((2 : ℝ) ^ (Nat.clog 2 (100 * n) - 1))⁻¹ := by
  have hlog : 0 < Nat.clog 2 (100 * n) := Nat.clog_pos (by decide) (by omega)
  have hexponent : Nat.clog 2 (100 * n) = (Nat.clog 2 (100 * n) - 1) + 1 := by omega
  unfold beta
  conv_lhs => rw [hexponent, pow_succ, mul_inv_rev]
  ring

end CompactIncidence
