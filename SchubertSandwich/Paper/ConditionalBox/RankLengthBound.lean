import SchubertSandwich.Paper.ConditionalBox.LengthGrowth
import SchubertSandwich.Paper.ConditionalSlabProjectedIntervals

/-! # The uniform width expression for the projected union -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- The interval width of a component is bounded by the displayed rank-power expression. -/
theorem targetSlab_width_le_rank {n d dim degree power constant : ℕ} {box : TargetSlab d}
    (hbox : box.Valid) (hn : 2 ≤ n) (hp : 1 ≤ power) (hd : d ≤ n ^ power)
    (hDim : dim ≤ n ^ power) (hDegree : degree ≤ n ^ power)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let F := (d : ℝ) * Real.sqrt d + 1
    let W := ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i
    let k := max (2 * power + 3) (2 * power * constant) + 1
    ((2 * max degree 1) ^ dim : ℕ) *
      ((Real.sqrt (max 1 dim : ℕ) * (roadmapPathBound dim degree constant : ℝ)) /
        box.lower box.pivot * (F * τ + W)) ≤ box.widthBound ((2 ^ (n ^ k) : ℕ) : ℝ) τ := by
  intro F W k
  let M : ℕ := (2 * max degree 1) ^ dim
  let L := Real.sqrt (max 1 dim : ℕ) * (roadmapPathBound dim degree constant : ℝ)
  let A := box.lower box.pivot
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    mul_nonneg ((hbox.1 i).2.1.trans (hbox.1 i).2.2.1) (hbox.1 i).1
  have hF : 1 ≤ F := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hDim' : Real.sqrt (max 1 dim : ℕ) ≤ ((dim + 1 : ℕ) : ℝ) := by
    have h : max 1 dim ≤ dim + 1 := max_le (by omega) (by omega)
    have h₁ : 1 ≤ max 1 dim := le_max_left _ _
    exact (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast h₁))).trans (by exact_mod_cast h)
  have hF' : F ≤ ((d ^ 2 + 1 : ℕ) : ℝ) := by
    dsimp only [F]
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · simp
    · have hs : Real.sqrt (d : ℝ) ≤ d :=
        Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast Nat.succ_le_of_lt hd'))
      rw [pow_two]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)) le_rfl
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hE : F * τ + W ≤ F * (τ + W) := by
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left hW hF)
  have hFactors : (M : ℝ) * L * F ≤ ((2 ^ (n ^ k) : ℕ) : ℝ) := by
    calc
      _ ≤ (M : ℝ) * (((dim + 1 : ℕ) : ℝ) * (roadmapPathBound dim degree constant : ℝ)) *
          ((d ^ 2 + 1 : ℕ) : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDim' (by positivity))
            (by positivity)
        · exact hF'
        · exact zero_le_one.trans hF
        · positivity
      _ = ((M * (dim + 1) * (d ^ 2 + 1) * roadmapPathBound dim degree constant : ℕ) : ℝ) := by
        push_cast
        ring
      _ ≤ _ := by exact_mod_cast targetSlab_factors_le (constant := constant) hn hp hd hDim hDegree
  change (M : ℝ) * (L / A * (F * τ + W)) ≤ _
  calc
    _ ≤ (M : ℝ) * (L / A * (F * (τ + W))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (div_nonneg hL hbox.2.le))
        (Nat.cast_nonneg _)
    _ = ((M : ℝ) * L * F) / A * (τ + W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hFactors hbox.2.le) (add_nonneg hτ hW)

end Sandwich
