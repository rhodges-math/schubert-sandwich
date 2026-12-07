import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Local constancy of the selected fiber count -/

noncomputable section

namespace ConditionalCounting

open Set Filter
open scoped Classical Topology

private theorem exists_disjoint_open_neighborhoods {ι Ω : Type*} [Finite ι]
    [TopologicalSpace Ω] [T2Space Ω] {x : ι → Ω} (hx : Function.Injective x) :
    ∃ U : ι → Set Ω, (∀ i, IsOpen (U i) ∧ x i ∈ U i) ∧ Pairwise (fun i j =>
      Disjoint (U i) (U j)) := by
  have h (i j : ι) : ∃ A B : Set Ω, IsOpen A ∧ IsOpen B ∧ x i ∈ A ∧ x j ∈ B ∧
      (i ≠ j → Disjoint A B) := by
    by_cases he : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, mem_univ _, mem_univ _, fun hn => (hn he).elim⟩
    · obtain ⟨A, B, hA, hB, hi, hj, hd⟩ := t2_separation (fun h => he (hx h))
      exact ⟨A, B, hA, hB, hi, hj, fun _ => hd⟩
  choose A B hA hB hi hj hd using h
  let U i := ⋂ j, A i j ∩ B j i
  refine ⟨U, fun i => ⟨isOpen_iInter_of_finite fun j => (hA i j).inter (hB j i),
    mem_iInter.mpr fun j => ⟨hi i j, hj j i⟩⟩, ?_⟩
  intro i j hij
  have hUi : U i ⊆ A i j := fun y hy => (mem_iInter.mp hy j).1
  have hUj : U j ⊆ B i j := fun y hy => (mem_iInter.mp hy i).2
  exact (hd i j hij).mono hUi hUj

variable {P Ω Y : Type*} [TopologicalSpace P] [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
  [TopologicalSpace Y] [T2Space Y]

/-- The branch-selected roots of a parameter-dependent map. -/
def selectedFiber (G : P × Ω → Y) (t : P → Y) (marker : Ω → ℝ) (c : ℝ) (p : P) : Set Ω :=
  {x | G (p, x) = t p ∧ marker x < c}

/-- A compact family has locally constant selected cardinality when each solution has a
locally unique continuation and the marker is separated from its threshold at all roots. -/
theorem isLocallyConstant_selectedFiberCard {G : P × Ω → Y} (hG : Continuous G)
    {t : P → Y} (ht : Continuous t) {marker : Ω → ℝ} (hm : Continuous marker) (c : ℝ)
    (hgap : ∀ p x, G (p, x) = t p → marker x ≠ c)
    (hlocal : ∀ p x, G (p, x) = t p → ∀ V : Set Ω, V ∈ 𝓝 x →
      ∃ U : Set Ω, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
        ∀ᶠ p' in 𝓝 p, ∃! x', x' ∈ U ∧ G (p', x') = t p') :
    IsLocallyConstant fun p => (selectedFiber G t marker c p).encard := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  let S := selectedFiber G t marker c p
  have he : S = {x | G (p, x) = t p ∧ marker x ≤ c} := by
    ext x
    exact and_congr_right fun hx => ⟨le_of_lt, fun h => lt_of_le_of_ne h (hgap p x hx)⟩
  have hS : IsCompact S := by
    rw [he]
    exact ((isClosed_eq (hG.comp (continuous_const.prodMk continuous_id)) continuous_const).inter
      (isClosed_le hm continuous_const)).isCompact
  have hs : S.Finite := by
    apply hS.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨U, hU, hxU, _, hcont⟩ := hlocal p x hx.1 univ univ_mem
    obtain ⟨a, ha, hau⟩ := hcont.self_of_nhds
    refine ⟨U, hU, Subset.antisymm ?_ (by rintro y rfl; exact ⟨hxU, hx⟩)⟩
    rintro y ⟨hyU, hy⟩
    exact (hau y ⟨hyU, hy.1⟩).trans (hau x ⟨hxU, hx.1⟩).symm
  let : Finite S := hs.to_subtype
  obtain ⟨D, hD, hDpair⟩ := exists_disjoint_open_neighborhoods
    (x := fun x : S => x.val) Subtype.val_injective
  let V (x : S) := D x ∩ {y | marker y < c}
  have hV (x : S) : V x ∈ 𝓝 x.val :=
    ((hD x).1.inter (isOpen_lt hm continuous_const)).mem_nhds ⟨(hD x).2, x.property.2⟩
  have hL (x : S) := hlocal p x.val x.property.1 (V x) (hV x)
  choose U hU hxU hsub hcont using hL
  let C := (⋃ x : S, U x)ᶜ
  let B : Set (P × Ω) := {z | G z = t z.1 ∧ marker z.2 ≤ c ∧ z.2 ∈ C}
  have hB : IsClosed B :=
    (isClosed_eq hG (ht.comp continuous_fst)).inter ((isClosed_le (hm.comp continuous_snd)
      continuous_const).inter ((isOpen_iUnion hU).isClosed_compl.preimage continuous_snd))
  have hp : p ∉ Prod.fst '' B := by
    rintro ⟨⟨q, x⟩, ⟨hx, hxm, hxC⟩, rfl⟩
    have hxS : x ∈ S := ⟨hx, lt_of_le_of_ne hxm (hgap q x hx)⟩
    exact hxC (mem_iUnion.mpr ⟨⟨x, hxS⟩, hxU ⟨x, hxS⟩⟩)
  have hno : ∀ᶠ p' in 𝓝 p, p' ∉ Prod.fst '' B :=
    (isClosedMap_fst_of_compactSpace B hB).isOpen_compl.mem_nhds hp
  filter_upwards [hno, Filter.eventually_all.mpr hcont] with p' hno' hall
  let S' := selectedFiber G t marker c p'
  choose y hy huniq using hall
  let f (x : S) : S' := ⟨y x, (hy x).2, (hsub x (hy x).1).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x x' he
      by_contra hne
      have he' : y x = y x' := congrArg Subtype.val he
      exact (Set.disjoint_left.mp (hDpair hne)) (hsub x (hy x).1).1
        (he'.symm ▸ (hsub x' (hy x').1).1)
    · intro y'
      have hyC : y'.val ∈ ⋃ x : S, U x := by
        by_contra hmiss
        exact hno' ⟨(p', y'.val), ⟨y'.property.1, y'.property.2.le, hmiss⟩, rfl⟩
      obtain ⟨x, hx⟩ := mem_iUnion.mp hyC
      exact ⟨x, Subtype.ext ((huniq x y'.val ⟨hx, y'.property.1⟩).symm)⟩

  exact (ENat.card_congr (Equiv.ofBijective f hf)).symm

end ConditionalCounting
