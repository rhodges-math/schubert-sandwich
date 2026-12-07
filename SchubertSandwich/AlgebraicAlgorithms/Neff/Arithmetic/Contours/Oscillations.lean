
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Oscillation counts in a signed remainder sequence -/

namespace PolynomialSystems

open Finset
open scoped BigOperators

/-- Edges of a nonzero sign list at which the sign changes. -/
def flipIndices (length : ℕ) (sign : ℕ → Bool) : Finset ℕ :=
  (range length).filter fun i => sign i ≠ sign (i + 1)

private def shiftIndex : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

/-- Interior positions where both neighboring edges change on the first list
and neither neighboring edge changes on the second list. -/
def oscillationIndices (length : ℕ) (first second : ℕ → Bool) : Finset ℕ :=
  let changed := flipIndices length first \ flipIndices length second
  changed ∩ changed.map shiftIndex

/-- A selected position has two successive changes in the first bit row and constancy across the
same positions in the second row. -/
theorem mem_oscillationIndices {length j : ℕ} {first second : ℕ → Bool} :
    j ∈ oscillationIndices length first second ↔
      j < length ∧ ∃ i, i + 1 = j ∧ first i ≠ first j ∧ first j ≠ first (j + 1) ∧
        second i = second j ∧ second j = second (j + 1) := by
  unfold oscillationIndices
  simp only [mem_inter, mem_map, mem_sdiff, flipIndices, mem_filter, mem_range,
    shiftIndex]
  constructor
  · rintro ⟨⟨⟨hj, hfirst⟩, hsecond⟩, i, ⟨⟨hi, hfirst'⟩, hsecond'⟩, hidx⟩
    exact ⟨hj, i, hidx, hidx ▸ hfirst', hfirst,
      hidx ▸ (not_not.mp fun hf => hsecond' ⟨hi, hf⟩),
      not_not.mp fun hf => hsecond ⟨hj, hf⟩⟩
  · rintro ⟨hj, i, hidx, hfirst', hfirst, hsecond', hsecond⟩
    subst j
    exact ⟨⟨⟨hj, hfirst⟩, fun h => h.2 hsecond⟩,
      i, ⟨⟨by omega, hfirst'⟩, fun h => h.2 hsecond'⟩, rfl⟩

/-- A large loss of variation forces many positions with both neighboring edges
changing in the first list and constant in the second list. -/
theorem twice_variation_drop_le_oscillations (length : ℕ) (first second : ℕ → Bool) :
    2 * ((flipIndices length first).card - (flipIndices length second).card) ≤
      (oscillationIndices length first second).card + length + 1 := by
  let A := flipIndices length first
  let B := flipIndices length second
  let E := A \ B
  have hE : E ⊆ range length := by
    intro i hi
    exact (mem_filter.mp (mem_sdiff.mp hi).1).1
  have hcard : A.card - B.card ≤ E.card := by
    have heq := Finset.card_sdiff_add_card_inter A B
    have hle : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    change A.card - B.card ≤ (A \ B).card
    omega
  have hu : E ∪ E.map shiftIndex ⊆ range (length + 1) := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with hi | hi
    · have h := mem_range.mp (hE hi)
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact Nat.succ_lt_succ (mem_range.mp (hE hj))
  have huc := Finset.card_le_card hu
  have h := Finset.card_union_add_card_inter E (E.map shiftIndex)
  rw [Finset.card_map] at h
  rw [Finset.card_range] at huc
  change 2 * (A.card - B.card) ≤ (E ∩ E.map shiftIndex).card + length + 1
  omega

private theorem sum_degree_drops (degree : ℕ → ℕ) (length : ℕ)
    (hdegree : ∀ i < length, degree (i + 1) < degree i) :
    (∑ i ∈ range length, (degree i - degree (i + 1))) + degree length = degree 0 := by
  induction length with
  | zero => simp
  | succ l ih =>
    have hprev := ih fun i hi => hdegree i (hi.trans (Nat.lt_succ_self l))
    have hlast := hdegree l (Nat.lt_succ_self l)
    rw [sum_range_succ]
    omega

/-- If the variation drop exceeds half the initial degree plus one half,
some oscillation index has a unit degree drop. -/
theorem exists_unitDrop_of_oscillationIndices (length : ℕ)
    (first second : ℕ → Bool) (degree : ℕ → ℕ)
    (hdegree : ∀ i < length, degree (i + 1) < degree i)
    (hvariation : degree 0 + 1 <
      2 * ((flipIndices length first).card - (flipIndices length second).card)) :
    ∃ i ∈ oscillationIndices length first second, degree (i - 1) = degree i + 1 := by
  classical
  let O := oscillationIndices length first second
  let marked := (range length).filter fun i => i + 1 ∈ O
  by_contra! hnone
  have hmap : marked.map shiftIndex = O := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact (mem_filter.mp hi).2
    · intro hj
      obtain ⟨hbound, i, hji, _, _, _, _⟩ := mem_oscillationIndices.mp hj
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hji ▸ hj⟩, hji⟩
  have hmcard : marked.card = O.card := by rw [← hmap, Finset.card_map]
  have hs : (∑ i ∈ range length, (1 + if i + 1 ∈ O then 1 else 0)) ≤
      ∑ i ∈ range length, (degree i - degree (i + 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hdrop := hdegree i (mem_range.mp hi)
    by_cases hm : i + 1 ∈ O
    · have hneq := hnone (i + 1) hm
      simp only [Nat.add_sub_cancel] at hneq
      simp only [hm, ite_true]
      omega
    · simp only [hm, ite_false, add_zero]
      omega
  have hsum : (∑ i ∈ range length, (1 + if i + 1 ∈ O then 1 else 0)) =
      length + O.card := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [marked, hmcard]
  rw [hsum] at hs
  have ht := sum_degree_drops degree length hdegree
  have hosc : 2 * ((flipIndices length first).card - (flipIndices length second).card) ≤
      O.card + length + 1 := twice_variation_drop_le_oscillations length first second
  omega

end PolynomialSystems
