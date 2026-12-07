import SchubertSandwich.RealAlgebraicSets.ProjectionUnionWidth
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Interval images of finitely many compact components -/

noncomputable section

namespace RealAlgebraicSets

open Set
open scoped ENNReal

/-- Continuous images of the connected components give a finite family of compact intervals.
A bound between endpoint values in one component bounds the length of its image. -/
theorem component_images_as_intervals {E : Type*} [TopologicalSpace E]
    {Z : Set E} (hcompact : IsCompact Z) {g : E → ℝ} (hg : ContinuousOn g Z)
    {M : ℕ} (hcount : ENat.card (ConnectedComponents Z) ≤ (M : ℕ∞))
    {B : ℝ} (hwidth : ∀ x ∈ Z, ∀ y ∈ connectedComponentIn Z x, g y - g x ≤ B) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), m ≤ M ∧ (∀ i, a i ≤ b i) ∧
      g '' Z = ⋃ i, Icc (a i) (b i) ∧ ∀ i, b i - a i ≤ B := by
  classical
  let C := ConnectedComponents Z
  let : Finite C := ENat.card_lt_top.mp (hcount.trans_lt (ENat.natCast_lt_top _))
  let : Fintype C := Fintype.ofFinite C
  let m := Fintype.card C
  have hm : m ≤ M := by
    simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_le] using hcount
  let e : C ≃ Fin m := Fintype.equivFin C
  let s (i : Fin m) : Z := Classical.choose (ConnectedComponents.surjective_coe (e.symm i))
  have hs (i) : ConnectedComponents.mk (s i) = e.symm i :=
    Classical.choose_spec (ConnectedComponents.surjective_coe (e.symm i))
  let comp (i : Fin m) := connectedComponentIn Z (s i).val
  let I (i : Fin m) := g '' comp i
  have hsub (i) : comp i ⊆ Z := connectedComponentIn_subset _ _
  have hI (i) : IsConnected (I i) ∧ IsCompact (I i) := by
    have hc : IsConnected (comp i) := isConnected_connectedComponentIn_iff.mpr (s i).property
    have hcp : IsCompact (comp i) := by
      let : CompactSpace Z := isCompact_iff_compactSpace.mp hcompact
      unfold comp
      rw [connectedComponentIn_eq_image (s i).property]
      exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
    exact ⟨hc.image _ (hg.mono (hsub i)), hcp.image_of_continuousOn (hg.mono (hsub i))⟩
  let a (i : Fin m) := sInf (I i)
  let b (i : Fin m) := sSup (I i)
  have hEq (i) : I i = Icc (a i) (b i) := eq_Icc_of_connected_compact (hI i).1 (hI i).2
  have hab (i) : a i ≤ b i := nonempty_Icc.mp ((hEq i) ▸ (hI i).1.nonempty)
  refine ⟨m, a, b, hm, hab, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let i := e (ConnectedComponents.mk (⟨x, hx⟩ : Z))
      have he : ConnectedComponents.mk (⟨x, hx⟩ : Z) = ConnectedComponents.mk (s i) := by
        rw [hs, e.symm_apply_apply]
      have hx' : x ∈ comp i := by
        unfold comp
        rw [connectedComponentIn_eq_image (s i).property]
        exact mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.mp he)
      exact mem_iUnion.mpr ⟨i, hEq i ▸ mem_image_of_mem _ hx'⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, rfl⟩ := (hEq i).symm ▸ hi
      exact mem_image_of_mem _ (hsub i hx)
  · intro i
    have ha : a i ∈ I i := (hEq i).symm ▸ left_mem_Icc.mpr (hab i)
    have hb : b i ∈ I i := (hEq i).symm ▸ right_mem_Icc.mpr (hab i)
    obtain ⟨x, hx, hax⟩ := ha
    obtain ⟨y, hy, hby⟩ := hb
    have hsame : comp i = connectedComponentIn Z x := connectedComponentIn_eq hx
    rw [← hby, ← hax]
    exact hwidth x (hsub i hx) y (hsame ▸ hy)

/-- A continuous image has at most as many components as its domain. -/
theorem componentCount_image_le {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {Z : Set E} {g : E → F} (hg : ContinuousOn g Z) :
    ENat.card (ConnectedComponents (g '' Z)) ≤ ENat.card (ConnectedComponents Z) := by
  let G (z : Z) : g '' Z := ⟨g z, mem_image_of_mem g z.property⟩
  have hc : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  have hs : Function.Surjective G := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨lift, hlift⟩ := (hc.connectedComponentsMap_surjective hs).hasRightInverse
  exact ENat.card_le_card_of_injective hlift.injective

end RealAlgebraicSets
