
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-! # Two order-statistic cuts of a finite family -/

namespace PolynomialSystems

open Finset

/-- A rank cut includes all copies of the pivot in its weak count and excludes them
from its strict count. -/
theorem exists_rank_cut {α ι : Type*} [LinearOrder α] [Fintype ι] (values : ι → α)
    {rank : ℕ} (hrank : 0 < rank) (hcard : rank ≤ Fintype.card ι) :
    ∃ cut : α, rank ≤ (univ.filter fun i => values i ≤ cut).card ∧
      (univ.filter fun i => values i < cut).card < rank := by
  classical
  let V : Finset α := univ.image values
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (hrank.trans_le hcard)
  let _ : Nonempty ι := hι
  have hV : V.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let candidates := V.filter fun cut => rank ≤ (univ.filter fun i => values i ≤ cut).card
  have hmax : V.max' hV ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩
    have hall : (univ.filter fun i => values i ≤ V.max' hV) = (univ : Finset ι) := by
      apply Finset.filter_eq_self.mpr
      intro i hi
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem values hi)
    rw [hall, Finset.card_univ]
    exact hcard
  have hcandidates : candidates.Nonempty := ⟨_, hmax⟩
  let cut := candidates.min' hcandidates
  have hcut : cut ∈ candidates := Finset.min'_mem _ _
  refine ⟨cut, (Finset.mem_filter.mp hcut).2, ?_⟩
  by_contra! hbad
  let lower : Finset ι := univ.filter fun i => values i < cut
  have hlower : lower.Nonempty := Finset.card_pos.mp (hrank.trans_le hbad)
  let lowerValues := lower.image values
  have hvalues : lowerValues.Nonempty := Finset.image_nonempty.mpr hlower
  let previous := lowerValues.max' hvalues
  have hprevious : previous ∈ lowerValues := Finset.max'_mem _ _
  obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp hprevious
  have hlt : previous < cut := hiv ▸ (Finset.mem_filter.mp hi).2
  have hins : previous ∈ V := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hiv⟩
  have hsub : lower ⊆ univ.filter (fun i => values i ≤ previous) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hj)⟩
  have hprior : previous ∈ candidates :=
    Finset.mem_filter.mpr ⟨hins, hbad.trans (Finset.card_le_card hsub)⟩
  exact hlt.not_ge (Finset.min'_le _ _ hprior)

/-- The dual rank cut counts the roots strictly above the selected value. -/
theorem exists_upper_rank_cut {α ι : Type*} [LinearOrder α] [Fintype ι] (values : ι → α)
    {rank : ℕ} (hrank : 0 < rank) (hcard : rank ≤ Fintype.card ι) :
    ∃ cut : α, rank ≤ (univ.filter fun i => cut ≤ values i).card ∧
      (univ.filter fun i => cut < values i).card < rank := by
  exact exists_rank_cut (α := αᵒᵈ) values hrank hcard

end PolynomialSystems
