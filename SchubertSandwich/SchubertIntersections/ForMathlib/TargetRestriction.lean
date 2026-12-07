import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-! # Restriction of proper maps and local homeomorphisms along target subsets -/

open Topology

/-- Local homeomorphisms at all points over a target subset remain local
after target restriction. -/
theorem IsLocalHomeomorphOn.restrictPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set Y}
    (hf : IsLocalHomeomorphOn f (f ⁻¹' s)) : IsLocalHomeomorph (s.restrictPreimage f) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U, hU, hfU⟩ :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (f := f) (s := f ⁻¹' s)).mp hf x.val x.prop
  let V : Set (f ⁻¹' s) := Subtype.val ⁻¹' U
  refine ⟨V, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
  let e : V ≃ₜ (U.domRestrict f) ⁻¹' s :=
    { toFun := fun z => ⟨⟨z.val.val, z.prop⟩, z.val.prop⟩
      invFun := fun z => ⟨⟨z.val.val, z.prop⟩, z.val.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val }
  exact (hfU.restrictPreimage s).comp e.isOpenEmbedding
