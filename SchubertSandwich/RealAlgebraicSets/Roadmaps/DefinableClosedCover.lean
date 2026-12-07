import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSetOperations
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmConnectedLimits

/-! # Gluing definable connectedness across a finite closed cover -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

omit [IsStrictOrderedRing K] in
private theorem boxClosed_union {A B : Set (Fin n → K)}
    (hA : boxClosure A ⊆ A) (hB : boxClosure B ⊆ B) :
    boxClosure (A ∪ B) ⊆ A ∪ B := by
  classical
  intro x hx
  by_contra he
  have hxA : x ∉ boxClosure A := fun h => he (Or.inl (hA h))
  have hxB : x ∉ boxClosure B := fun h => he (Or.inr (hB h))
  change (¬∀ r > (0 : K), ∃ y ∈ A, ∀ i, |y i - x i| < r) at hxA
  change (¬∀ r > (0 : K), ∃ y ∈ B, ∀ i, |y i - x i| < r) at hxB
  simp only [not_forall] at hxA hxB
  obtain ⟨a, ha, hnotA⟩ := hxA
  obtain ⟨b, hb, hnotB⟩ := hxB
  obtain ⟨y, hy, hd⟩ := hx (min a b) (lt_min ha hb)
  rcases hy with h | h
  · exact hnotA ⟨y, h, fun i => (hd i).trans_le (min_le_left _ _)⟩
  · exact hnotB ⟨y, h, fun i => (hd i).trans_le (min_le_right _ _)⟩

omit [IsStrictOrderedRing K] in
private theorem boxOpenWithin_compl {A : Set (Fin n → K)}
    (hA : boxClosure A ⊆ A) (B : Set (Fin n → K)) : BoxOpenWithin B Aᶜ := by
  classical
  intro x hx
  have hnot : x ∉ boxClosure A := fun h => hx.2 (hA h)
  change (¬∀ r > (0 : K), ∃ y ∈ A, ∀ i, |y i - x i| < r) at hnot
  simp only [not_forall] at hnot
  obtain ⟨r, hr, h⟩ := hnot
  exact ⟨r, hr, fun y _ hnear hA' => h ⟨y, hA', hnear⟩⟩

private theorem exists_definable_closed_finset_union {ι : Type*}
    (C : ι → PolynomiallyDefinableSet K n) (s : Finset ι)
    (hC : ∀ i ∈ s, boxClosure (C i).points ⊆ (C i).points) :
    ∃ P : PolynomiallyDefinableSet K n,
      P.points = ⋃ i ∈ s, (C i).points ∧ boxClosure P.points ⊆ P.points := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let P : PolynomiallyDefinableSet K n :=
      ⟨0, Fin.elim0, .quantifierFree (.truth false)⟩
    have hP : P.points = ∅ := by
      ext x
      change (false = true) ↔ False
      simp
    refine ⟨P, by simp [hP], ?_⟩
    rw [hP]
    intro x hx
    obtain ⟨y, hy, _⟩ := hx 1 zero_lt_one
    exact hy.elim
  | insert i s hi ih =>
    obtain ⟨P, hP, hc⟩ := ih fun j hj => hC j (Finset.mem_insert_of_mem hj)
    refine ⟨(C i).union P, ?_, ?_⟩
    · rw [points_union, hP]
      ext x
      simp only [mem_union, mem_iUnion, Finset.mem_insert]
      aesop
    · rw [points_union]
      exact boxClosed_union (hC i (Finset.mem_insert_self _ _)) hc

omit [IsStrictOrderedRing K] in
/-- A relatively open set remains relatively open on a smaller domain. -/
theorem BoxOpenWithin.restrict {S T U : Set (Fin n → K)}
    (h : BoxOpenWithin S U) (hsub : T ⊆ S) : BoxOpenWithin T U := by
  intro x hx
  obtain ⟨r, hr, hnear⟩ := h x ⟨hsub hx.1, hx.2⟩
  exact ⟨r, hr, fun y hy => hnear y (hsub hy)⟩

omit [IsStrictOrderedRing K] in
/-- A definably connected set covered by two relatively open disjoint
definable regions is wholly contained in one of them. -/
theorem IsDefinablyConnected.subset_or_subset {S : Set (Fin n → K)}
    (hS : IsDefinablyConnected S) (U V : PolynomiallyDefinableSet K n)
    (hU : BoxOpenWithin S U.points) (hV : BoxOpenWithin S V.points)
    (hcover : S ⊆ U.points ∪ V.points) (hd : Disjoint (S ∩ U.points) (S ∩ V.points)) :
    S ⊆ U.points ∨ S ⊆ V.points := by
  classical
  by_cases hu : S ⊆ U.points
  · exact Or.inl hu
  refine Or.inr ?_
  intro x hx
  rcases hcover hx with hxU | hxV
  · exfalso
    apply hS.2 U V hU hV hcover hd ⟨x, hx, hxU⟩
    change ¬∀ y ∈ S, y ∈ U.points at hu
    simp only [not_forall] at hu
    obtain ⟨y, hy, hyU⟩ := hu
    exact ⟨y, hy, (hcover hy).resolve_left hyU⟩
  · exact hxV

/-- If the traces of all members of a finite closed cover are connected
and the intersections of different members lie in the tracing set, the
whole trace of the connected cover is connected. -/
theorem isDefinablyConnected_of_closed_cover
    {ι : Type*} [Fintype ι] (C : ι → PolynomiallyDefinableSet K n)
    (hC : ∀ i, boxClosure (C i).points ⊆ (C i).points)
    (hconn : IsDefinablyConnected (⋃ i, (C i).points)) (W : Set (Fin n → K))
    (hmeets : ∀ i, IsDefinablyConnected ((C i).points ∩ W))
    (hsep : ∀ i j, i ≠ j → (C i).points ∩ (C j).points ⊆ W) :
    IsDefinablyConnected ((⋃ i, (C i).points) ∩ W) := by
  classical
  let base := ⋃ i, (C i).points
  let trace := base ∩ W
  have hsub (i : ι) : (C i).points ∩ W ⊆ trace := fun _ hx =>
    ⟨mem_iUnion.mpr ⟨i, hx.1⟩, hx.2⟩
  obtain ⟨x, hx⟩ := hconn.1
  obtain ⟨i, _⟩ := mem_iUnion.mp hx
  refine ⟨(hmeets i).1.mono (hsub i), ?_⟩
  intro U V hU hV hcover hd hneU hneV
  let lefts := Finset.univ.filter fun i => (C i).points ∩ W ⊆ U.points
  let rights := Finset.univ.filter fun i => ¬(C i).points ∩ W ⊆ U.points
  have hside (i : ι) : (C i).points ∩ W ⊆ U.points ∨ (C i).points ∩ W ⊆ V.points := by
    apply (hmeets i).subset_or_subset U V (hU.restrict (hsub i)) (hV.restrict (hsub i))
    · exact (hsub i).trans hcover
    · apply Set.disjoint_left.mpr
      intro z hz hz'
      exact Set.disjoint_left.mp hd ⟨hsub i hz.1, hz.2⟩ ⟨hsub i hz'.1, hz'.2⟩
  obtain ⟨L, hL, hLc⟩ := exists_definable_closed_finset_union C lefts (fun i _ => hC i)
  obtain ⟨R, hR, hRc⟩ := exists_definable_closed_finset_union C rights (fun i _ => hC i)
  have hLR : Disjoint L.points R.points := by
    rw [hL, hR]
    apply Set.disjoint_left.mpr
    intro z hzL hzR
    obtain ⟨l, hl, hzL⟩ := mem_iUnion₂.mp hzL
    obtain ⟨r, hr, hzR⟩ := mem_iUnion₂.mp hzR
    have hl' := (Finset.mem_filter.mp hl).2
    have hr' := (Finset.mem_filter.mp hr).2
    have hlr : l ≠ r := fun he => hr' (he ▸ hl')
    have hzW := hsep l r hlr ⟨hzL, hzR⟩
    exact Set.disjoint_left.mp hd
      ⟨hsub l ⟨hzL, hzW⟩, hl' ⟨hzL, hzW⟩⟩
      ⟨hsub r ⟨hzR, hzW⟩, ((hside r).resolve_left hr') ⟨hzR, hzW⟩⟩
  have hcover' : base ⊆ L.points ∪ R.points := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases hj' : (C j).points ∩ W ⊆ U.points
    · exact Or.inl (hL.symm ▸ mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hj'⟩, hj⟩)
    · exact Or.inr (hR.symm ▸ mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hj'⟩, hj⟩)
  have hbL : (base ∩ R.compl.points).Nonempty := by
    rw [points_compl]
    obtain ⟨z, hz, hzU⟩ := hneU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz.1
    have hj' : (C j).points ∩ W ⊆ U.points := by
      rcases hside j with h | h
      · exact h
      · exact (Set.disjoint_left.mp hd ⟨hz, hzU⟩ ⟨hz, h ⟨hj, hz.2⟩⟩).elim
    have hzL : z ∈ L.points :=
      hL.symm ▸ mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, hj⟩
    exact ⟨z, hz.1, fun hr => Set.disjoint_left.mp hLR hzL hr⟩
  have hbR : (base ∩ L.compl.points).Nonempty := by
    rw [points_compl]
    obtain ⟨z, hz, hzV⟩ := hneV
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz.1
    have hj' : ¬(C j).points ∩ W ⊆ U.points := fun h =>
      Set.disjoint_left.mp hd ⟨hz, h ⟨hj, hz.2⟩⟩ ⟨hz, hzV⟩
    have hzR : z ∈ R.points :=
      hR.symm ▸ mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, hj⟩
    exact ⟨z, hz.1, fun hl => Set.disjoint_left.mp hLR hl hzR⟩
  apply hconn.2 R.compl L.compl _ _ _ _ hbL hbR
  · exact boxOpenWithin_compl hRc base
  · exact boxOpenWithin_compl hLc base
  · intro z hz
    rcases hcover' hz with hl | hr
    · exact Or.inl fun h => Set.disjoint_left.mp hLR hl h
    · exact Or.inr fun h => Set.disjoint_left.mp hLR h hr
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (hcover' hz.1).elim hz'.2 hz.2

end RealAlgebraicSets
