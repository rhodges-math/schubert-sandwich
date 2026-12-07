import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Recursion of the roadmap: general connectivity lemmas and slab cells

Two topological lemmas used for Lemmas 15.8 and 15.9 of Basu, Pollack and Roy (*Algorithms in Real
Algebraic Geometry*, 2nd ed., Section 15.2), and the choice of the slabs around the distinguished
values.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- A component of a closed set is closed. -/
theorem isClosed_componentIn_of_isClosed {F : Set X} (hF : IsClosed F) (x : X) :
    IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine closure_subset_iff_isClosed.1 ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hF)
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- A preconnected subset of `F` meeting the component of `F` at `x` lies in it. -/
theorem subset_connectedComponentIn_of_meets {F S : Set X} {x : X} (hS : IsPreconnected S)
    (hSF : S ⊆ F) (hmeet : (S ∩ connectedComponentIn F x).Nonempty) :
    S ⊆ connectedComponentIn F x := by
  obtain ⟨y, hyS, hyx⟩ := hmeet
  rw [connectedComponentIn_eq hyx]
  exact hS.subset_connectedComponentIn hyS hSF

/-- Gluing (Lemma 15.9): if a preconnected set `C` is covered by finitely many closed subsets
whose traces on
`T` are preconnected, and any two of them that meet already meet inside `T`, then `C ∩ T` is
preconnected. -/
theorem isPreconnected_inter_of_closed_cover {C T : Set X} (hC : IsPreconnected C)
    (𝓔 : Set (Set X)) (hfin : 𝓔.Finite) (hclosed : ∀ e ∈ 𝓔, IsClosed e) (hsub : ∀ e ∈ 𝓔, e ⊆ C)
    (hcover : C ⊆ ⋃₀ 𝓔) (hpre : ∀ e ∈ 𝓔, IsPreconnected (e ∩ T))
    (hmeet : ∀ e ∈ 𝓔, ∀ e' ∈ 𝓔, (e ∩ e').Nonempty → (e ∩ e' ∩ T).Nonempty) :
    IsPreconnected (C ∩ T) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hs huv
  have hside : ∀ e ∈ 𝓔, e ∩ T ⊆ u ∨ e ∩ T ⊆ v := by
    intro e he
    refine (isPreconnected_iff_subset_of_disjoint.1 (hpre e he)) u v hu hv ?_ ?_
    · exact fun y hy => hs ⟨hsub e he hy.1, hy.2⟩
    · refine subset_empty_iff.1 fun y hy => ?_
      rw [← huv]
      exact ⟨⟨hsub e he hy.1.1, hy.1.2⟩, hy.2⟩
  have hfinU : {e ∈ 𝓔 | e ∩ T ⊆ u}.Finite := hfin.subset (sep_subset _ _)
  have hfinV : {e ∈ 𝓔 | ¬ e ∩ T ⊆ u}.Finite := hfin.subset (sep_subset _ _)
  have hcU : IsClosed (⋃₀ {e ∈ 𝓔 | e ∩ T ⊆ u}) := by
    rw [sUnion_eq_biUnion]
    exact hfinU.isClosed_biUnion fun e he => hclosed e he.1
  have hcV : IsClosed (⋃₀ {e ∈ 𝓔 | ¬ e ∩ T ⊆ u}) := by
    rw [sUnion_eq_biUnion]
    exact hfinV.isClosed_biUnion fun e he => hclosed e he.1
  have hcov : C ⊆ ⋃₀ {e ∈ 𝓔 | e ∩ T ⊆ u} ∪ ⋃₀ {e ∈ 𝓔 | ¬ e ∩ T ⊆ u} := by
    intro y hy
    obtain ⟨e, he, hye⟩ := hcover hy
    by_cases h : e ∩ T ⊆ u
    · exact Or.inl ⟨e, ⟨he, h⟩, hye⟩
    · exact Or.inr ⟨e, ⟨he, h⟩, hye⟩
  have hdisj : C ∩ (⋃₀ {e ∈ 𝓔 | e ∩ T ⊆ u} ∩ ⋃₀ {e ∈ 𝓔 | ¬ e ∩ T ⊆ u}) = ∅ := by
    refine subset_empty_iff.1 fun y hy => ?_
    obtain ⟨_, ⟨e, ⟨he, heu⟩, hye⟩, ⟨e', ⟨he', heu'⟩, hye'⟩⟩ := hy
    obtain ⟨z, ⟨hze, hze'⟩, hzT⟩ := hmeet e he e' he' ⟨y, hye, hye'⟩
    have hzv : z ∈ v := ((hside e' he').resolve_left heu') ⟨hze', hzT⟩
    have : z ∈ C ∩ T ∩ (u ∩ v) := ⟨⟨hsub e he hze, hzT⟩, heu ⟨hze, hzT⟩, hzv⟩
    rw [huv] at this
    exact this
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hC) _ _ hcU hcV hcov hdisj with h | h
  · left
    intro y hy
    obtain ⟨e, ⟨he, heu⟩, hye⟩ := h hy.1
    exact heu ⟨hye, hy.2⟩
  · right
    intro y hy
    obtain ⟨e, ⟨he, heu⟩, hye⟩ := h hy.1
    exact (hside e he).resolve_left heu ⟨hye, hy.2⟩

/-- A preconnected nonempty center together with preconnected sets that are empty or meet it. -/
theorem isPreconnected_union_iUnion_of_center {ι : Type*} {K : Set X} (Q : ι → Set X)
    (hK : IsPreconnected K) (hKne : K.Nonempty)
    (hQ : ∀ i, Q i = ∅ ∨ (IsPreconnected (Q i) ∧ (Q i ∩ K).Nonempty)) :
    IsPreconnected (K ∪ ⋃ i, Q i) := by
  obtain ⟨x, hx⟩ := hKne
  have hU : K ∪ ⋃ i, Q i = ⋃ i : Option ι, (K ∪ Option.elim i ∅ Q) := by
    ext y
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨none, Or.inl h⟩
      · exact ⟨some i, Or.inr h⟩
    · rintro ⟨i, h | h⟩
      · exact Or.inl h
      · cases i with
        | none => exact absurd h (notMem_empty y)
        | some i => exact Or.inr ⟨i, h⟩
  rw [hU]
  refine isPreconnected_iUnion ⟨x, mem_iInter.2 fun i => Or.inl hx⟩ fun i => ?_
  cases i with
  | none => simpa using hK
  | some i =>
    rcases hQ i with h | ⟨hQi, hmeet⟩
    · simpa [h] using hK
    · obtain ⟨y, hyQ, hyK⟩ := hmeet
      exact hK.union' ⟨y, hyK, hyQ⟩ hQi

end Topology

section Cells

/-- The lower end of the slab around a distinguished value `v`: halfway to the previous one,
or `-R`. -/
noncomputable def cellLow (Dist : Finset ℝ) (R v : ℝ) : ℝ :=
  if h : (Dist.filter (· < v)).Nonempty then ((Dist.filter (· < v)).max' h + v) / 2 else -R

/-- The upper end of the slab around a distinguished value `v`: halfway to the next one, or `R`. -/
noncomputable def cellHigh (Dist : Finset ℝ) (R v : ℝ) : ℝ :=
  if h : (Dist.filter (v < ·)).Nonempty then (v + (Dist.filter (v < ·)).min' h) / 2 else R

/-- The lower boundary of the cell is at most its selected coordinate. -/
theorem cellLow_le (Dist : Finset ℝ) {R v : ℝ} (hv : -R < v) : cellLow Dist R v ≤ v := by
  unfold cellLow
  split_ifs with h
  · have := (Finset.mem_filter.1 ((Dist.filter (· < v)).max'_mem h)).2
    linarith
  · exact hv.le

/-- The upper boundary of the cell is at least its selected coordinate. -/
theorem le_cellHigh (Dist : Finset ℝ) {R v : ℝ} (hv : v < R) : v ≤ cellHigh Dist R v := by
  unfold cellHigh
  split_ifs with h
  · have := (Finset.mem_filter.1 ((Dist.filter (v < ·)).min'_mem h)).2
    linarith
  · exact hv.le

/-- The slab around `v` contains no other distinguished value. -/
theorem eq_of_mem_cell {Dist : Finset ℝ} {R v w : ℝ} (hw : w ∈ Dist)
    (hmem : w ∈ Icc (cellLow Dist R v) (cellHigh Dist R v)) : w = v := by
  rcases lt_trichotomy w v with hlt | heq | hgt
  · exfalso
    have hf : w ∈ Dist.filter (· < v) := Finset.mem_filter.2 ⟨hw, hlt⟩
    have hle := (Dist.filter (· < v)).le_max' w hf
    have hmax := (Finset.mem_filter.1 ((Dist.filter (· < v)).max'_mem ⟨w, hf⟩)).2
    have h1 := hmem.1
    unfold cellLow at h1
    split_ifs at h1 with h'
    · linarith
    · exact h' ⟨w, hf⟩
  · exact heq
  · exfalso
    have hf : w ∈ Dist.filter (v < ·) := Finset.mem_filter.2 ⟨hw, hgt⟩
    have hle := (Dist.filter (v < ·)).min'_le w hf
    have hmin := (Finset.mem_filter.1 ((Dist.filter (v < ·)).min'_mem ⟨w, hf⟩)).2
    have h1 := hmem.2
    unfold cellHigh at h1
    split_ifs at h1 with h'
    · linarith
    · exact h' ⟨w, hf⟩

/-- The slabs cover `(-R, R)`: a value lies in the slab of a nearest distinguished value. -/
theorem exists_mem_cell {Dist : Finset ℝ} (hne : Dist.Nonempty) {R t : ℝ} (ht : |t| < R) :
    ∃ v ∈ Dist, t ∈ Icc (cellLow Dist R v) (cellHigh Dist R v) := by
  obtain ⟨v, hv, hmin⟩ := Dist.exists_min_image (fun w => |t - w|) hne
  refine ⟨v, hv, ?_, ?_⟩
  · unfold cellLow
    split_ifs with h
    · have hw := Finset.mem_filter.1 ((Dist.filter (· < v)).max'_mem h)
      have := hmin _ hw.1
      have hlt := hw.2
      rcases abs_cases (t - v) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (t - (Dist.filter (· < v)).max' h) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        linarith
    · linarith [neg_abs_le t]
  · unfold cellHigh
    split_ifs with h
    · have hw := Finset.mem_filter.1 ((Dist.filter (v < ·)).min'_mem h)
      have := hmin _ hw.1
      have hlt := hw.2
      rcases abs_cases (t - v) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (t - (Dist.filter (v < ·)).min' h) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        linarith
    · linarith [le_abs_self t]

end Cells

end RealAlgebraicSets.RoadmapProof
