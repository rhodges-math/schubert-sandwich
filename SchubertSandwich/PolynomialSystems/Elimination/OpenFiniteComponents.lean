import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Constructions

/-! # Open neighborhoods in spaces with finitely many connected components -/

namespace PolynomialSystems

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

/-- A space with finitely many components has open connected components. -/
theorem isOpen_component_of_finite [Finite (ConnectedComponents X)] (x : X) :
    IsOpen (connectedComponent x) := by
  let : T1Space (ConnectedComponents X) := ⟨fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    apply ConnectedComponents.isQuotientMap_coe.isClosed_preimage.mp
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent⟩
  have ho : IsOpen ({ConnectedComponents.mk x} : Set (ConnectedComponents X)) := isOpen_discrete _
  have hp := ho.preimage ConnectedComponents.continuous_coe
  rwa [connectedComponents_preimage_singleton] at hp

/-- Relative neighborhoods in a finite-component subset can be restricted to the
component that contains the point. -/
theorem component_mem_nhdsWithin_of_finite {S : Set X} [Finite (ConnectedComponents S)]
    {x : X} (hx : x ∈ S) : connectedComponentIn S x ∈ 𝓝[S] x := by
  let a : S := ⟨x, hx⟩
  rw [← map_nhds_subtype_val (x := a), connectedComponentIn_eq_image hx]
  apply Filter.mem_map.mpr
  rw [Set.preimage_image_eq _ Subtype.val_injective]
  exact (isOpen_component_of_finite a).mem_nhds mem_connectedComponent

end PolynomialSystems
