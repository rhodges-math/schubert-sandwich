import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableClosedCover
import Mathlib.Logic.Relation

/-! # Components from a finite cover by definably connected sets -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

omit [IsStrictOrderedRing K] in
private theorem boxClosure_union_eq (A B : Set (Fin n → K)) :
    boxClosure (A ∪ B) = boxClosure A ∪ boxClosure B := by
  ext x
  constructor
  · intro hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨hA, hB⟩ := hnot
    change ¬∀ r > (0 : K), ∃ y ∈ A, ∀ i, |y i - x i| < r at hA
    change ¬∀ r > (0 : K), ∃ y ∈ B, ∀ i, |y i - x i| < r at hB
    simp only [not_forall] at hA hB
    obtain ⟨a, ha, hA⟩ := hA
    obtain ⟨b, hb, hB⟩ := hB
    obtain ⟨y, hy, hn⟩ := hx _ (lt_min ha hb)
    rcases hy with hy | hy
    · exact hA ⟨y, hy, fun i => (hn i).trans_le (min_le_left _ _)⟩
    · exact hB ⟨y, hy, fun i => (hn i).trans_le (min_le_right _ _)⟩
  · intro hx r hr
    rcases hx with h | h
    · obtain ⟨y, hy, hn⟩ := h r hr
      exact ⟨y, Or.inl hy, hn⟩
    · obtain ⟨y, hy, hn⟩ := h r hr
      exact ⟨y, Or.inr hy, hn⟩

private theorem boxClosure_finset_iUnion {ι : Type*}
    (C : ι → Set (Fin n → K)) (s : Finset ι) :
    boxClosure (⋃ i ∈ s, C i) = ⋃ i ∈ s, boxClosure (C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    ext x
    exact ⟨fun hx => by obtain ⟨y, hy, _⟩ := hx 1 zero_lt_one; exact hy.elim, False.elim⟩
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, boxClosure_union_eq, ih]

omit [IsStrictOrderedRing K] in
/-- A finite union has a single polynomial description. -/
theorem exists_definable_finset_iUnion {ι : Type*}
    (C : ι → PolynomiallyDefinableSet K n) (s : Finset ι) :
    ∃ P : PolynomiallyDefinableSet K n, P.points = ⋃ i ∈ s, (C i).points := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let P : PolynomiallyDefinableSet K n := ⟨0, Fin.elim0, .quantifierFree (.truth false)⟩
    refine ⟨P, ?_⟩
    ext x
    change (false = true) ↔ _
    simp
  | insert i s hi ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨(C i).union P, by rw [points_union, hP, Finset.set_biUnion_insert]⟩

/-- A subset of a set is a component if it is definably connected and
every connected subset meeting it is contained in it. -/
def IsDefinableComponent (A C : Set (Fin n → K)) : Prop :=
  C ⊆ A ∧ IsDefinablyConnected C ∧
    ∀ D : Set (Fin n → K), D ⊆ A → IsDefinablyConnected D → (C ∩ D).Nonempty → D ⊆ C

/-- One cell touches the closure of another. -/
def coverClosureContact {ι : Type*} (C : ι → PolynomiallyDefinableSet K n) (i j : ι) : Prop :=
  ((C i).points ∩ boxClosure (C j).points).Nonempty

/-- The cells in one equivalence class of the closure-contact graph. -/
noncomputable def componentIndices {ι : Type*} [Fintype ι]
    (C : ι → PolynomiallyDefinableSet K n) (i : ι) : Finset ι :=
  open Classical in Finset.univ.filter (Relation.EqvGen (coverClosureContact C) i)

omit [IsStrictOrderedRing K] in
/-- Membership in the component's index set is equivalence closure of contact. -/
theorem mem_componentIndices {ι : Type*} [Fintype ι]
    (C : ι → PolynomiallyDefinableSet K n) (i j : ι) :
    j ∈ componentIndices C i ↔ Relation.EqvGen (coverClosureContact C) i j := by
  classical
  simp [componentIndices]

private theorem eqv_trans {ι : Type*} {r : ι → ι → Prop} {i j l : ι}
    (h₁ : Relation.EqvGen r i j) (h₂ : Relation.EqvGen r j l) : Relation.EqvGen r i l :=
  .trans _ _ _ h₁ h₂

private theorem eqv_symm {ι : Type*} {r : ι → ι → Prop} {i j : ι}
    (h : Relation.EqvGen r i j) : Relation.EqvGen r j i :=
  .symm _ _ h

private def trace {ι : Type*} (C : ι → PolynomiallyDefinableSet K n) (s : Finset ι) :
    Set (Fin n → K) := ⋃ i ∈ s, (C i).points

omit [IsStrictOrderedRing K] in
private theorem trace_definablyConnected {ι : Type*} [Fintype ι]
    (C : ι → PolynomiallyDefinableSet K n) (hC : ∀ i, (C i).points.Nonempty → IsDefinablyConnected
      (C i).points)
    (i : ι) (hi : (C i).points.Nonempty) : IsDefinablyConnected (trace C (componentIndices C i))
      := by
  classical
  let D := trace C (componentIndices C i)
  have hmem (j : ι) : Relation.EqvGen (coverClosureContact C) i j → (C j).points ⊆ D :=
    fun h _ hx => mem_iUnion₂.mpr ⟨j, (mem_componentIndices C i j).mpr h, hx⟩
  refine ⟨hi.mono (hmem i (.refl i)), ?_⟩
  intro U V hU hV hcover hd hneU hneV
  have hside (j : ι) (hj : Relation.EqvGen (coverClosureContact C) i j) :
      (C j).points ⊆ U.points ∨ (C j).points ⊆ V.points := by
    have hsub := hmem j hj
    by_cases hn : (C j).points.Nonempty
    · apply (hC j hn).subset_or_subset U V (hU.restrict hsub) (hV.restrict hsub) (hsub.trans hcover)
      exact hd.mono (inter_subset_inter_left _ hsub) (inter_subset_inter_left _ hsub)
    · exact Or.inl fun x hx => (hn ⟨x, hx⟩).elim
  have hstep {j l : ι} (hj : Relation.EqvGen (coverClosureContact C) i j)
      (hl : Relation.EqvGen (coverClosureContact C) i l) (hjl : coverClosureContact C j l) :
      ((C j).points ⊆ U.points) ↔ ((C l).points ⊆ U.points) := by
    obtain ⟨z, hzj, hzl⟩ := hjl
    have hzd := hmem j hj hzj
    constructor
    · intro h
      rcases hside l hl with hl' | hl'
      · exact hl'
      · obtain ⟨r, hr, hnear⟩ := hU z ⟨hzd, h hzj⟩
        obtain ⟨y, hy, hyz⟩ := hzl r hr
        have hyd := hmem l hl hy
        exact (Set.disjoint_left.mp hd ⟨hyd, hnear y hyd hyz⟩ ⟨hyd, hl' hy⟩).elim
    · intro h
      rcases hside j hj with hj' | hj'
      · exact hj'
      · obtain ⟨r, hr, hnear⟩ := hV z ⟨hzd, hj' hzj⟩
        obtain ⟨y, hy, hyz⟩ := hzl r hr
        have hyd := hmem l hl hy
        exact (Set.disjoint_left.mp hd ⟨hyd, h hy⟩ ⟨hyd, hnear y hyd hyz⟩).elim
  have hpath {j l : ι} (h : Relation.EqvGen (coverClosureContact C) j l)
      (hj : Relation.EqvGen (coverClosureContact C) i j) :
      (C j).points ⊆ U.points ↔ (C l).points ⊆ U.points := by
    induction h with
    | rel x y he => exact hstep hj (eqv_trans hj (.rel x y he)) he
    | refl _ => rfl
    | symm _ _ h ih => exact (ih (eqv_trans hj (eqv_symm h))).symm
    | trans _ _ _ h₁ _ ih₁ ih₂ => exact (ih₁ hj).trans (ih₂ (eqv_trans hj h₁))
  obtain ⟨x, hxD, hxU⟩ := hneU
  obtain ⟨y, hyD, hyV⟩ := hneV
  obtain ⟨j, hji, hx⟩ := mem_iUnion₂.mp hxD
  obtain ⟨l, hli, hy⟩ := mem_iUnion₂.mp hyD
  have hj := (mem_componentIndices C i j).mp hji
  have hl := (mem_componentIndices C i l).mp hli
  have hjU : (C j).points ⊆ U.points := (hside j hj).resolve_right
    (fun h => Set.disjoint_left.mp hd ⟨hxD, hxU⟩ ⟨hxD, h hx⟩)
  have hlU := (hpath (eqv_trans (eqv_symm hj) hl) hj).mp hjU
  exact Set.disjoint_left.mp hd ⟨hyD, hlU hy⟩ ⟨hyD, hyV⟩

private theorem trace_relClosed {ι : Type*} [Fintype ι]
    (C : ι → PolynomiallyDefinableSet K n) (i : ι) :
    (⋃ j, (C j).points) ∩ boxClosure (trace C (componentIndices C i)) ⊆
      trace C (componentIndices C i) := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx.1
  have hcl := hx.2
  rw [trace, boxClosure_finset_iUnion] at hcl
  obtain ⟨l, hli, hl⟩ := mem_iUnion₂.mp hcl
  have h := (mem_componentIndices C i l).mp hli
  have hlj : coverClosureContact C j l := ⟨x, hj, hl⟩
  exact mem_iUnion₂.mpr ⟨j, (mem_componentIndices C i j).mpr (eqv_trans h (.symm _ _
    (.rel _ _ hlj))), hj⟩

omit [IsStrictOrderedRing K] in
private theorem boxOpenWithin_compl_of_relClosed {A B : Set (Fin n → K)}
    (hB : A ∩ boxClosure B ⊆ B) : BoxOpenWithin A Bᶜ := by
  intro x hx
  have hnot : x ∉ boxClosure B := fun h => hx.2 (hB ⟨hx.1, h⟩)
  change ¬∀ r > (0 : K), ∃ y ∈ B, ∀ i, |y i - x i| < r at hnot
  simp only [not_forall] at hnot
  obtain ⟨r, hr, h⟩ := hnot
  exact ⟨r, hr, fun y _ hnear hy => h ⟨y, hy, hnear⟩⟩

/-- The union of the closure-contact class of a nonempty member of a
finite connected cover is a definable component. -/
theorem exists_component_union_of_finite_cover {ι : Type*} [Fintype ι]
    (C : ι → PolynomiallyDefinableSet K n)
    (hC : ∀ i, (C i).points.Nonempty → IsDefinablyConnected (C i).points)
    (i : ι) (hi : (C i).points.Nonempty) :
    ∃ P : PolynomiallyDefinableSet K n, P.points = ⋃ j ∈ componentIndices C i, (C j).points ∧
      IsDefinableComponent (⋃ j, (C j).points) P.points := by
  classical
  let s := componentIndices C i
  let t := Finset.univ \ s
  let A := ⋃ i, (C i).points
  obtain ⟨P, hP⟩ := exists_definable_finset_iUnion C s
  obtain ⟨Q, hQ⟩ := exists_definable_finset_iUnion C t
  have hPA : P.points ⊆ A := fun z hz => by
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp (hP ▸ hz)
    exact mem_iUnion.mpr ⟨j, hj⟩
  have hQA : Q.points ⊆ A := fun z hz => by
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp (hQ ▸ hz)
    exact mem_iUnion.mpr ⟨j, hj⟩
  have hset : A = P.points ∪ Q.points := by
    refine le_antisymm ?_ (union_subset hPA hQA)
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    by_cases h : j ∈ s
    · exact Or.inl (hP.symm ▸ mem_iUnion₂.mpr ⟨j, h, hj⟩)
    · exact Or.inr (hQ.symm ▸ mem_iUnion₂.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩, hj⟩)
  have hPQ : Disjoint P.points Q.points := by
    apply Set.disjoint_left.mpr
    intro y hyP hyQ
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hP ▸ hyP)
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.mp (hQ ▸ hyQ)
    have hlj : coverClosureContact C l j := ⟨y, hyl, fun r hr => ⟨y, hyj, fun _ => by simp [hr]⟩⟩
    exact (Finset.mem_sdiff.mp hl).2 ((mem_componentIndices C i l).mpr
      (eqv_trans ((mem_componentIndices C i j).mp hj) (.symm _ _ (.rel _ _ hlj))))
  have hPc : A ∩ boxClosure P.points ⊆ P.points := hP.symm ▸ trace_relClosed C i
  have hQc : A ∩ boxClosure Q.points ⊆ Q.points := by
    intro y hy
    rcases (hset ▸ hy.1 : y ∈ P.points ∪ Q.points) with hyP | hyQ
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hP ▸ hyP)
      have h := hy.2
      rw [hQ, boxClosure_finset_iUnion] at h
      obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.mp h
      have hjl : coverClosureContact C j l := ⟨y, hyj, hyl⟩
      exact ((Finset.mem_sdiff.mp hl).2 ((mem_componentIndices C i l).mpr
        (eqv_trans ((mem_componentIndices C i j).mp hj) (.rel _ _ hjl)))).elim
    · exact hyQ
  refine ⟨P, hP, hPA, hP.symm ▸ trace_definablyConnected C hC i hi, ?_⟩
  intro D hDA hD hne
  have hleft : D ⊆ P.compl.points ∨ D ⊆ Q.compl.points := by
    apply hD.subset_or_subset P.compl Q.compl
    · exact (boxOpenWithin_compl_of_relClosed hPc).restrict hDA
    · exact (boxOpenWithin_compl_of_relClosed hQc).restrict hDA
    · intro y hy
      change y ∉ P.points ∨ y ∉ Q.points
      by_cases h : y ∈ P.points
      · exact Or.inr (Set.disjoint_left.mp hPQ h)
      · exact Or.inl h
    · apply Set.disjoint_left.mpr
      intro y hy₁ hy₂
      exact ((hset ▸ hDA hy₁.1 : y ∈ P.points ∪ Q.points).elim hy₁.2 hy₂.2)
  obtain ⟨y, hyP, hyD⟩ := hne
  have hD' := hleft.resolve_left (fun h => h hyD hyP)
  intro y hy
  exact (hset ▸ hDA hy : y ∈ P.points ∪ Q.points).resolve_right (hD' hy)

end RealAlgebraicSets
