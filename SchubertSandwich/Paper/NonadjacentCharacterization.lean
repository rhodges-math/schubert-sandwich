import SchubertSandwich.Paper.RestrictedSchubert

/-! # Recognizing nonadjacent products on positions

A permutation in the restriction fixes each position or exchanges it with its immediate
neighbor. The increasing list of exchange cuts recovers the product.
-/

namespace Sandwich

open Schubert.FinPermutation

/-- Each position is fixed or belongs to a two-cycle on neighboring positions. -/
def NeighborInvolution {n : ℕ} (v : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, (v i).val ≤ i.val + 1 ∧ i.val ≤ (v i).val + 1 ∧ v (v i) = i

/-- The simple swap at a zero-based cut. -/
def simpleCutSwap {n : ℕ} (cut : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  adjacentTransposition (adjacentPositionOfIndex cut)

private theorem swapAt_fixes {n : ℕ} (cut : Fin (n - 1)) (i : Fin n)
    (hl : i.val ≠ cut.val) (hr : i.val ≠ cut.val + 1) : simpleCutSwap cut i = i :=
  Equiv.swap_apply_of_ne_of_ne (fun h => hl (congrArg Fin.val h))
    (fun h => hr (congrArg Fin.val h))

/-- The product fixes a position outside all chosen pairs. -/
theorem nonadjacentProduct_apply_untouched {n : ℕ} (cuts : List (Fin (n - 1))) (i : Fin n)
    (hi : ∀ cut ∈ cuts, i.val ≠ cut.val ∧ i.val ≠ cut.val + 1) :
    ((cuts.map simpleCutSwap).prod) i = i := by
  induction cuts with
  | nil => rfl
  | cons cut cuts ih =>
      have htail := ih (fun c hc => hi c (List.mem_cons_of_mem _ hc))
      have hcut := hi cut (List.mem_cons_self ..)
      change simpleCutSwap cut (((cuts.map simpleCutSwap).prod) i) = i
      rw [htail, swapAt_fixes cut i hcut.1 hcut.2]

/-- On the endpoints of a chosen cut the product acts by that simple swap. -/
theorem nonadjacentProduct_apply_member {n : ℕ} {cuts : List (Fin (n - 1))}
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val)) {cut : Fin (n - 1)}
    (hcut : cut ∈ cuts) (i : Fin n) (hi : i.val = cut.val ∨ i.val = cut.val + 1) :
    ((cuts.map simpleCutSwap).prod) i = simpleCutSwap cut i := by
  induction cuts with
  | nil => simp at hcut
  | cons head cuts ih =>
      obtain ⟨hle, htail⟩ := List.pairwise_cons.mp hcuts
      change simpleCutSwap head (((cuts.map simpleCutSwap).prod) i) = simpleCutSwap cut i
      rcases List.mem_cons.mp hcut with heq | hmem
      · subst head
        rw [nonadjacentProduct_apply_untouched]
        intro j hj
        have h := hle j hj
        constructor <;> omega
      · rw [ih htail hmem]
        have hsep := hle cut hmem
        have hloc : (simpleCutSwap cut i).val = cut.val ∨
            (simpleCutSwap cut i).val = cut.val + 1 := by
          rcases hi with hl | hr
          · have heq : i = (adjacentPositionOfIndex cut).left := Fin.ext hl
            right
            rw [heq, simpleCutSwap, adjacentTransposition, Equiv.swap_apply_left]
            rfl
          · have heq : i = (adjacentPositionOfIndex cut).right := Fin.ext hr
            left
            rw [heq, simpleCutSwap, adjacentTransposition, Equiv.swap_apply_right]
            rfl
        apply swapAt_fixes <;> omega

private theorem neighbor_of_product {n : ℕ} (cuts : List (Fin (n - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val)) :
    NeighborInvolution (cuts.map simpleCutSwap).prod := by
  intro i
  classical
  by_cases h : ∃ cut ∈ cuts, i.val = cut.val ∨ i.val = cut.val + 1
  · obtain ⟨cut, hc, hi⟩ := h
    have happly := nonadjacentProduct_apply_member hcuts hc i hi
    rw [happly]
    rcases hi with hl | hr
    · have heq : i = (adjacentPositionOfIndex cut).left := Fin.ext hl
      subst i
      rw [show simpleCutSwap cut (adjacentPositionOfIndex cut).left =
          (adjacentPositionOfIndex cut).right from Equiv.swap_apply_left _ _,
        nonadjacentProduct_apply_member hcuts hc _ (Or.inr rfl)]
      refine ⟨le_rfl, by rw [AdjacentPosition.right_val]; omega, ?_⟩
      exact Equiv.swap_apply_right _ _
    · have heq : i = (adjacentPositionOfIndex cut).right := Fin.ext hr
      subst i
      rw [show simpleCutSwap cut (adjacentPositionOfIndex cut).right =
          (adjacentPositionOfIndex cut).left from Equiv.swap_apply_right _ _,
        nonadjacentProduct_apply_member hcuts hc _ (Or.inl rfl)]
      refine ⟨by rw [AdjacentPosition.right_val]; omega, le_rfl, ?_⟩
      exact Equiv.swap_apply_left _ _
  · have hfix := nonadjacentProduct_apply_untouched cuts i (by
      intro c hc
      exact not_or.mp (fun hi => h ⟨c, hc, hi⟩))
    rw [hfix, hfix]
    exact ⟨Nat.le_succ _, Nat.le_succ _, rfl⟩

private def forwardCuts {n : ℕ} (v : Equiv.Perm (Fin n)) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).filter fun cut =>
    v (adjacentPositionOfIndex cut).left == (adjacentPositionOfIndex cut).right

private theorem mem_forwardCuts {n : ℕ} (v : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) :
    cut ∈ forwardCuts v ↔ v (adjacentPositionOfIndex cut).left =
      (adjacentPositionOfIndex cut).right := by
  simp only [forwardCuts, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]

private theorem forwardCuts_pairwise {n : ℕ} {v : Equiv.Perm (Fin n)} (hv : NeighborInvolution v) :
    (forwardCuts v).Pairwise (fun i j => i.val + 1 < j.val) := by
  unfold forwardCuts
  rw [List.pairwise_filter]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij hleft hright
  simp only [List.getElem_finRange] at hleft hright ⊢
  change i + 1 < j
  by_contra hn
  have hnext : i + 1 = j := by omega
  let a : AdjacentPosition n := adjacentPositionOfIndex
    ⟨i, by simpa only [List.length_finRange] using hi⟩
  let b : AdjacentPosition n := adjacentPositionOfIndex
    ⟨j, by simpa only [List.length_finRange] using hj⟩
  have hfirst : v a.left = a.right := beq_iff_eq.mp hleft
  have hsecond : v b.left = b.right := beq_iff_eq.mp hright
  have heq : a.right = b.left := Fin.ext hnext
  have hback := (hv a.left).2.2
  rw [hfirst, heq, hsecond] at hback
  have hvals := congrArg Fin.val hback
  change j + 1 = i at hvals
  omega

/-- The positional check exactly recognizes the nonadjacent product restriction. -/
theorem simpleProduct_iff_neighborInvolution {n : ℕ} (v : Equiv.Perm (Fin n)) :
    IsNonadjacentSimpleProduct v ↔ NeighborInvolution v := by
  constructor
  · rintro ⟨cuts, hcuts, rfl⟩
    exact neighbor_of_product cuts hcuts
  · intro hv
    have hcuts := forwardCuts_pairwise hv
    refine ⟨forwardCuts v, hcuts, ?_⟩
    change v = ((forwardCuts v).map simpleCutSwap).prod
    apply Equiv.ext
    intro i
    obtain ⟨hr, hl, hback⟩ := hv i
    by_cases hf : v i = i
    · rw [hf, nonadjacentProduct_apply_untouched]
      intro cut hc
      have hforward := (mem_forwardCuts v cut).mp hc
      have hreverse := (hv (adjacentPositionOfIndex cut).left).2.2
      rw [hforward] at hreverse
      constructor
      · intro heq
        have hi : i = (adjacentPositionOfIndex cut).left := Fin.ext heq
        rw [hi, hforward] at hf
        exact (adjacentPositionOfIndex cut).left_ne_right hf.symm
      · intro heq
        have hi : i = (adjacentPositionOfIndex cut).right := Fin.ext heq
        rw [hi, hreverse] at hf
        exact (adjacentPositionOfIndex cut).left_ne_right hf
    · have hval : (v i).val ≠ i.val := fun h => hf (Fin.ext h)
      rcases (show (v i).val = i.val + 1 ∨ (v i).val + 1 = i.val by omega) with hnext | hprev
      · let cut : Fin (n - 1) := ⟨i.val, by have h := (v i).isLt; omega⟩
        have hleft : (adjacentPositionOfIndex cut).left = i := Fin.ext rfl
        have hright : (adjacentPositionOfIndex cut).right = v i := Fin.ext hnext.symm
        have hc := (mem_forwardCuts v cut).mpr (by rw [hleft, hright])
        rw [nonadjacentProduct_apply_member hcuts hc i (Or.inl rfl), ← hleft, simpleCutSwap,
          adjacentTransposition, Equiv.swap_apply_left]
        exact (congrArg v hleft).trans hright.symm
      · let cut : Fin (n - 1) := ⟨(v i).val, by have h := i.isLt; omega⟩
        have hleft : (adjacentPositionOfIndex cut).left = v i := Fin.ext rfl
        have hright : (adjacentPositionOfIndex cut).right = i := Fin.ext hprev
        have hc := (mem_forwardCuts v cut).mpr (by rw [hleft, hright, hback])
        rw [nonadjacentProduct_apply_member hcuts hc i (Or.inr hprev.symm), ← hright, simpleCutSwap,
          adjacentTransposition, Equiv.swap_apply_right]
        exact (congrArg v hright).trans hleft.symm

end Sandwich
