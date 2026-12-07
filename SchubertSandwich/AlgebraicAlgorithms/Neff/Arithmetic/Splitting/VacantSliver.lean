
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A vacant slope band about a splitting point -/

namespace PolynomialSystems

open Finset
open scoped BigOperators

private theorem unitInterval_indices_card_le_two (N : ℕ) (t : ℝ) :
    ((range N).filter fun j : ℕ => (j : ℝ) ≤ t ∧ t ≤ j + 1).card ≤ 2 := by
  let S := (range N).filter fun j : ℕ => (j : ℝ) ≤ t ∧ t ≤ j + 1
  by_cases he : S = ∅
  · change S.card ≤ _
    simp [he]
  have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  let m := S.min' hs
  have hm := (Finset.mem_filter.mp (show m ∈ S from Finset.min'_mem _ _)).2
  have hsub : S ⊆ ({m, m + 1} : Finset ℕ) := by
    intro j hj
    have hjlow : m ≤ j := Finset.min'_le S j hj
    have hjhi : j ≤ m + 1 := by
      have h := (Finset.mem_filter.mp hj).2.1.trans hm.2
      exact_mod_cast h
    have : j = m ∨ j = m + 1 := by omega
    simpa using this
  change S.card ≤ _
  exact (Finset.card_le_card hsub).trans (by simp)

private noncomputable def blockedSlopeBands (N : ℕ) (D x : ℝ) (root : ℂ) : Finset ℕ :=
  (range N).filter fun j =>
    (j : ℝ) / D * |root.re - x| ≤ |root.im| ∧
      |root.im| ≤ ((j : ℝ) + 1) / D * |root.re - x|

private theorem blockedSlopeBands_card_le_two (N : ℕ) {D x : ℝ} (hD : 0 < D) (root : ℂ)
    (hn : (x : ℂ) ≠ root) : (blockedSlopeBands N D x root).card ≤ 2 := by
  let d := |root.re - x|
  rcases eq_or_lt_of_le (abs_nonneg (root.re - x)) with hzero | hd
  · have hre : root.re = x := sub_eq_zero.mp (abs_eq_zero.mp hzero.symm)
    have him : root.im ≠ 0 := by
      intro h
      exact hn (Complex.ext (by simp [hre]) (by simp [h]))
    have hnot : blockedSlopeBands N D x root = ∅ := by
      unfold blockedSlopeBands
      apply Finset.filter_eq_empty_iff.mpr
      intro j _ hh
      have hhi := hh.2
      rw [← hzero, mul_zero] at hhi
      exact (not_lt_of_ge hhi) (abs_pos.mpr him)
    simp [hnot]
  · have hpos : 0 < d / D := div_pos hd hD
    let t := |root.im| / (d / D)
    have heq : blockedSlopeBands N D x root =
        (range N).filter fun j : ℕ => (j : ℝ) ≤ t ∧ t ≤ j + 1 := by
      ext j
      simp only [blockedSlopeBands, mem_filter]
      apply and_congr_right
      intro _
      change ((j : ℝ) / D * d ≤ |root.im| ∧ |root.im| ≤ ((j : ℝ) + 1) / D * d) ↔
        (j : ℝ) ≤ |root.im| / (d / D) ∧ |root.im| / (d / D) ≤ (j : ℝ) + 1
      rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
      simp only [div_mul_eq_mul_div, mul_div_assoc]
    rw [heq]
    exact unitInterval_indices_card_le_two N t

/-- Among twice the root count plus one closed bands at a point away from every root,
one band and its reflections are vacant. -/
theorem exists_vacantSlopeBand {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    {D x : ℝ} (hD : 0 < D) (hroots : ∀ i, (x : ℂ) ≠ roots i) :
    ∃ j < 2 * Fintype.card ι + 1, ∀ i,
      |(roots i).im| < (j : ℝ) / D * |(roots i).re - x| ∨
        ((j : ℝ) + 1) / D * |(roots i).re - x| < |(roots i).im| := by
  classical
  let N := 2 * Fintype.card ι + 1
  let band := fun i : ι => blockedSlopeBands N D x (roots i)
  let bad := Finset.univ.biUnion band
  have hb : bad.card ≤ 2 * Fintype.card ι := calc
    _ ≤ ∑ i : ι, (band i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : ι, 2 := Finset.sum_le_sum fun i _ =>
      blockedSlopeBands_card_le_two N hD (roots i) (hroots i)
    _ = _ := by simp [mul_comm]
  have hs : ¬ range N ⊆ bad := by
    intro h
    have hcard := Finset.card_le_card h
    rw [Finset.card_range] at hcard
    dsimp [N] at hcard
    omega
  obtain ⟨j, hj, hn⟩ := Finset.not_subset.mp hs
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  intro i
  have hm : j ∉ band i := fun h => hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)
  change j ∉ blockedSlopeBands N D x (roots i) at hm
  rw [blockedSlopeBands, Finset.mem_filter, and_iff_right hj] at hm
  simpa only [not_and_or, not_le] using hm

end PolynomialSystems
