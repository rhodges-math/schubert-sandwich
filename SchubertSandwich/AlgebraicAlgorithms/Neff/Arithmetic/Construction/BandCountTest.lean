
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.SplittingList

/-! # Testing the vacant slope band by two exact counts -/

namespace PolynomialSystems

open Finset
open scoped Classical

/-- At positive slope, narrowing a cone preserves inclusion in the original cone. -/
theorem splittingCone_mono (side : Bool) (x : ℝ) {low high : ℝ}
    (hlow : 0 < low) (h : low ≤ high) {z : ℂ} (hz : splittingCone side x low z) :
    splittingCone side x high z := by
  let d := if side then z.re - x else x - z.re
  change |z.im| ≤ low * d at hz
  change |z.im| ≤ high * d
  have hd : 0 ≤ d := by
    by_contra! he
    linarith [abs_nonneg z.im, mul_neg_of_pos_of_neg hlow he]
  exact hz.trans (mul_le_mul_of_nonneg_right h hd)

/-- If the two boundary slopes miss the roots, equal cone counts imply the
whole closed slope band is vacant. At zero slope the absence of real roots
makes the lower count zero in both directions. -/
theorem vacantSlopeBand_of_equal_coneCounts {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    {x low high : ℝ} (hlow : 0 ≤ low) (hslope : low ≤ high)
    (hlo : ∀ i, |(roots i).im| ≠ low * |(roots i).re - x|)
    (hcount : ∀ side,
      (univ.filter fun i => splittingCone side x low (roots i)).card =
        (univ.filter fun i => splittingCone side x high (roots i)).card) :
    ∀ i, |(roots i).im| < low * |(roots i).re - x| ∨
      high * |(roots i).re - x| < |(roots i).im| := by
  have hsets (side : Bool) : (univ.filter fun i => splittingCone side x low (roots i)) =
      (univ.filter fun i => splittingCone side x high (roots i)) := by
    apply Finset.eq_of_subset_of_card_le _ (hcount side).ge
    intro i hi
    obtain ⟨hi, hz⟩ := Finset.mem_filter.mp hi
    rcases hlow.lt_or_eq with hp | he
    · exact Finset.mem_filter.mpr ⟨hi, splittingCone_mono side x hp hslope hz⟩
    · change |(roots i).im| ≤ low * _ at hz
      rw [← he, zero_mul] at hz
      exfalso
      apply hlo i
      rw [← he, zero_mul]
      exact hz.antisymm (abs_nonneg _)
  intro i
  by_cases hsmall : |(roots i).im| < low * |(roots i).re - x|
  · exact Or.inl hsmall
  right
  by_contra! hlarge
  let side := decide (x ≤ (roots i).re)
  have hcoord : (if side then (roots i).re - x else x - (roots i).re) = |(roots i).re - x| := by
    by_cases h : x ≤ (roots i).re
    · simp [side, h, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [side, h, abs_of_neg (sub_neg.mpr (lt_of_not_ge h)), neg_sub]
  have hs : i ∈ univ.filter (fun j => splittingCone side x high (roots j)) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change |(roots i).im| ≤ high * _
    rwa [hcoord]
  rw [← hsets side] at hs
  have h := (Finset.mem_filter.mp hs).2
  change |(roots i).im| ≤ low * _ at h
  rw [hcoord] at h
  exact hsmall (h.lt_of_ne (hlo i))

/-- The middle slope of a tested band balances whenever the larger cone
balances. -/
theorem splittingCone_midpoint_card_le {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (side : Bool) (x : ℝ) {low high : ℝ} (hlow : 0 ≤ low) (h : low < high) :
    (univ.filter fun i => splittingCone side x ((low + high) / 2) (roots i)).card ≤
      (univ.filter fun i => splittingCone side x high (roots i)).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hu, hi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu, splittingCone_mono side x (by linarith) (by linarith) hi⟩


/-- A vacant band has the same enclosed roots at both edge slopes. -/
theorem splittingCone_filters_eq_of_vacantBand {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (side : Bool) {x low high : ℝ} (hlow : 0 ≤ low) (hband : low < high)
    (hroot : ∀ i, |(roots i).im| < low * |(roots i).re - x| ∨
      high * |(roots i).re - x| < |(roots i).im|) :
    (univ.filter fun i => splittingCone side x low (roots i)) =
      (univ.filter fun i => splittingCone side x high (roots i)) := by
  have hhigh : 0 < high := hlow.trans_lt hband
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    rcases hlow.lt_or_eq with hpos | he
    · exact splittingCone_mono side x hpos hband.le hi
    · change |(roots i).im| ≤ low * _ at hi
      rw [← he, zero_mul] at hi
      rcases hroot i with h | h
      · exfalso
        rw [← he, zero_mul] at h
        exact (abs_nonneg _).not_gt h
      · linarith [mul_nonneg hhigh.le (abs_nonneg ((roots i).re - x))]
  · intro hi
    let d := if side then (roots i).re - x else x - (roots i).re
    change |(roots i).im| ≤ high * d at hi
    change |(roots i).im| ≤ low * d
    have hd : 0 ≤ d := by
      by_contra! h
      linarith [abs_nonneg (roots i).im, mul_neg_of_pos_of_neg hhigh h]
    have he : |(roots i).re - x| = d := by
      cases side
      · change 0 ≤ x - (roots i).re at hd
        change |(roots i).re - x| = x - (roots i).re
        rw [abs_sub_comm, abs_of_nonneg hd]
      · exact abs_of_nonneg hd
    have h := hroot i
    rw [he] at h
    exact h.elim LT.lt.le (fun h => False.elim (hi.not_gt h))

end PolynomialSystems
