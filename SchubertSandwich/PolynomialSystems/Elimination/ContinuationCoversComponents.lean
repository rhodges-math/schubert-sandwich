import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions.SumProd

/-! # Continuous sample sections of connected sign components -/

namespace PolynomialSystems

open Set

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] [PreconnectedSpace T]

/-- If every connected fiber component meets a continuous sample section,
then every connected component of the total set reaches the whole base. -/
theorem component_proj_univ_of_sections (S : Set (T × X))
    (hSection : ∀ (t : T) (x : X), (t, x) ∈ S →
      ∃ f : T → X, Continuous f ∧ (∀ s, (s, f s) ∈ S) ∧
        f t ∈ connectedComponentIn {y | (t, y) ∈ S} x)
    (t : T) (x : X) (hx : (t, x) ∈ S) :
    Prod.fst '' connectedComponentIn S (t, x) = univ := by
  obtain ⟨f, hContinuous, hIn, hAt⟩ := hSection t x hx
  have hFiber : (t, f t) ∈ connectedComponentIn S (t, x) := by
    let emb : X → T × X := fun y => (t, y)
    have hEmb : Continuous emb := continuous_const.prodMk continuous_id
    have hImg := hEmb.continuousOn.image_connectedComponentIn_subset
      (s := {y : X | (t, y) ∈ S}) (a := x) hx
    apply connectedComponentIn_mono (t, x) (show emb '' {y : X | (t, y) ∈ S} ⊆ S from by
      rintro _ ⟨y, hy, rfl⟩
      exact hy)
    exact hImg (mem_image_of_mem emb hAt)
  let graph : T → T × X := fun s => (s, f s)
  have hGraph : Continuous graph := continuous_id.prodMk hContinuous
  have hGraph' : IsPreconnected (range graph) := isPreconnected_range hGraph
  have hSub : range graph ⊆ connectedComponentIn S (t, f t) :=
    hGraph'.subset_connectedComponentIn (mem_range_self t) (range_subset_iff.mpr hIn)
  rw [← connectedComponentIn_eq hFiber] at hSub
  refine (subset_univ _).antisymm (fun s _ => ?_)
  exact ⟨graph s, hSub (mem_range_self _), rfl⟩

end PolynomialSystems
