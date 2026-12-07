import SchubertSandwich.Paper.NonadjacentCharacterization
import Mathlib.Data.List.Sort

/-! # Recovering the simple factors from adjacent descents -/

namespace Sandwich

open Encodings Schubert.FinPermutation

private theorem image_position_of_product {n : ℕ} {cuts : List (Fin (n - 1))}
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val)) (p : Fin n) :
    let v := (cuts.map simpleCutSwap).prod
    v p = p ∨
      (∃ cut ∈ cuts, p = (adjacentPositionOfIndex cut).left ∧
        v p = (adjacentPositionOfIndex cut).right) ∨
      (∃ cut ∈ cuts, p = (adjacentPositionOfIndex cut).right ∧
        v p = (adjacentPositionOfIndex cut).left) := by
  classical
  dsimp only
  by_cases h : ∃ cut ∈ cuts, p.val = cut.val ∨ p.val = cut.val + 1
  · obtain ⟨cut, hc, hp⟩ := h
    rw [nonadjacentProduct_apply_member hcuts hc p hp]
    rcases hp with hl | hr
    · have hp : p = (adjacentPositionOfIndex cut).left := Fin.ext hl
      exact Or.inr (Or.inl ⟨cut, hc, hp, by
        rw [hp, simpleCutSwap, adjacentTransposition, Equiv.swap_apply_left]⟩)
    · have hp : p = (adjacentPositionOfIndex cut).right := Fin.ext hr
      exact Or.inr (Or.inr ⟨cut, hc, hp, by
        rw [hp, simpleCutSwap, adjacentTransposition, Equiv.swap_apply_right]⟩)
  · left
    apply nonadjacentProduct_apply_untouched
    intro cut hc
    exact not_or.mp (fun hp => h ⟨cut, hc, hp⟩)

/-- In a product of separated simple swaps, the adjacent descents are exactly the chosen cuts. -/
theorem nonadjacentProduct_descent_iff {n : ℕ} {cuts : List (Fin (n - 1))}
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val)) (cut : Fin (n - 1)) :
    let a := adjacentPositionOfIndex cut
    let v := (cuts.map simpleCutSwap).prod
    v a.right < v a.left ↔ cut ∈ cuts := by
  let a := adjacentPositionOfIndex cut
  let v := (cuts.map simpleCutSwap).prod
  change v a.right < v a.left ↔ cut ∈ cuts
  constructor
  · intro h
    by_contra hnot
    have hl : v a.left ≤ a.left := by
      rcases image_position_of_product hcuts a.left with hf | hf | hf
      · rw [hf]
      · obtain ⟨c, hc, heq, _⟩ := hf
        have hcut : cut = c := Fin.ext (congrArg (fun i : Fin n => i.val) heq)
        exact (hnot (hcut ▸ hc)).elim
      · obtain ⟨c, _, heq, hval⟩ := hf
        rw [hval]
        exact le_of_lt ((adjacentPositionOfIndex c).left_lt_right.trans_le heq.symm.le)
    have hr : a.right ≤ v a.right := by
      rcases image_position_of_product hcuts a.right with hf | hf | hf
      · rw [hf]
      · obtain ⟨c, _, heq, hval⟩ := hf
        rw [hval, heq]
        exact (adjacentPositionOfIndex c).left_lt_right.le
      · obtain ⟨c, hc, heq, _⟩ := hf
        have hx := congrArg Fin.val heq
        change cut.val + 1 = c.val + 1 at hx
        have hcut : cut = c := Fin.ext (by omega)
        exact (hnot (hcut ▸ hc)).elim
    exact (not_lt_of_ge (hl.trans (a.left_lt_right.le.trans hr))) h
  · intro hm
    change ((cuts.map simpleCutSwap).prod) a.right < ((cuts.map simpleCutSwap).prod) a.left
    rw [nonadjacentProduct_apply_member hcuts hm _ (Or.inr rfl),
      nonadjacentProduct_apply_member hcuts hm _ (Or.inl rfl)]
    change Equiv.swap a.left a.right a.right < Equiv.swap a.left a.right a.left
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    exact a.left_lt_right


/-- The adjacent descents of the middle permutation, in increasing order. -/
def simpleDescentCuts {n : ℕ} (v : Equiv.Perm (Fin n)) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).filter fun cut =>
    decide (v (adjacentPositionOfIndex cut).right < v (adjacentPositionOfIndex cut).left)

private theorem simpleDescentCuts_sorted {n : ℕ} (v : Equiv.Perm (Fin n)) :
    (simpleDescentCuts v).SortedLT := by
  have hfin : (List.finRange (n - 1)).SortedLT := by
    apply List.Pairwise.sortedLT
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hlt
    simp only [List.getElem_finRange]
    exact hlt
  exact (hfin.pairwise.filter _).sortedLT

/-- Recovering the cuts as descents, requiring nonadjacency, and multiplying their swaps
recognizes exactly the required middle factors. -/
theorem nonadjacentSimpleProduct_iff_descents {n : ℕ} (v : Equiv.Perm (Fin n)) :
    IsNonadjacentSimpleProduct v ↔
      (simpleDescentCuts v).Pairwise (fun i j => i.val + 1 < j.val) ∧
      v = ((simpleDescentCuts v).map simpleCutSwap).prod := by
  constructor
  · rintro ⟨cuts, hcuts, hv⟩
    have hsorted : cuts.SortedLT := (hcuts.imp (fun h => show _ < _ from by omega)).sortedLT
    have heq : simpleDescentCuts v = cuts := by
      apply (simpleDescentCuts_sorted v).eq_of_mem_iff hsorted
      intro cut
      simp only [simpleDescentCuts, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      rw [hv]
      exact nonadjacentProduct_descent_iff hcuts cut
    rw [heq]
    exact ⟨hcuts, hv⟩
  · rintro ⟨hcuts, hv⟩
    exact ⟨simpleDescentCuts v, hcuts, hv⟩

/-- On valid input, sorted descents and their local product test recognize the restriction. -/
theorem nonadjacentSchubertCode_iff_descents {code : List Bool} (h : PaperTripleValid code) :
    let v := inputPermutation 1 (paperTripleToInternal code)
      (validPermutationTriple_translation h)
    NonadjacentSchubertCode code ↔
      (simpleDescentCuts v).Pairwise (fun a b => a.val + 1 < b.val) ∧
      v = ((simpleDescentCuts v).map simpleCutSwap).prod := by
  dsimp only
  rw [← nonadjacentSimpleProduct_iff_descents]
  constructor
  · rintro ⟨_, hv⟩
    exact hv
  · exact fun hv => ⟨h, hv⟩

end Sandwich
