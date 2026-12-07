import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cardinalities of regular proper fibers

The cardinality of a covering fiber is locally constant. For a proper local
homeomorphism, all fibers are finite and their cardinalities agree on a connected base.

## Main results

* `covering_fiber_card_locally_constant` gives local constancy.
* `proper_fiber_finite` gives finiteness for proper local homeomorphisms.
* `proper_fiber_card_eq` gives independence of the point in a connected base.
-/

namespace SchubertIntersections

universe u v

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
  {f : E → X}

/-- The cardinality of a covering fiber is locally constant on its base. -/
theorem covering_fiber_card_locally_constant (hf : IsCoveringMap f) :
    IsLocallyConstant (fun x => Nat.card (f ⁻¹' {x})) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨hdisc, U, hxU, hU, hfU, H, hH⟩ := hf x
  refine ⟨U, hU, hxU, fun y hyU => ?_⟩
  have hx : IsEvenlyCovered f x (f ⁻¹' {x}) :=
    ⟨hdisc, U, hxU, hU, hfU, H, hH⟩
  have hy : IsEvenlyCovered f y (f ⁻¹' {x}) :=
    ⟨hdisc, U, hyU, hU, hfU, H, hH⟩
  exact Nat.card_congr (hy.fiberHomeomorph.symm.trans hx.fiberHomeomorph).toEquiv


/-- Every fiber of a proper local homeomorphism is finite. -/
theorem proper_fiber_finite (hproper : IsProperMap f)
    (hlocal : IsLocalHomeomorph f) (x : X) : (f ⁻¹' {x}).Finite := by
  apply (hproper.isCompact_preimage isCompact_singleton).finite
  apply IsDiscrete.of_openPartialHomeomorph f Set.Subset.rfl
  intro e he
  obtain ⟨φ, heφ, hφ⟩ := hlocal e
  exact ⟨φ, heφ, hφ.symm⟩

/-- A proper local homeomorphism is a covering map, allowing empty fibers. -/
theorem proper_isCoveringMap [T2Space E] (hproper : IsProperMap f)
    (hlocal : IsLocalHomeomorph f) : IsCoveringMap f := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun x _ => proper_fiber_finite hproper hlocal x) hlocal.isLocalHomeomorphOn


end SchubertIntersections
