import SchubertSandwich.RealAlgebraicSets.Roadmaps.UniformDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSublevelBoundaries

/-! # Components inside one component of a larger set -/

namespace RealAlgebraicSets

open Set PolynomialSystems

variable {K : Type*} [Field K] [LinearOrder K] {n : ℕ}

/-- A component of a smaller set clipped to one larger component is
already a component of the smaller set. -/
theorem IsDefinableComponent.of_nested_component
    {A B C D : Set (Fin n → K)} (hC : IsDefinableComponent A C)
    (hBA : B ⊆ A) (hD : IsDefinableComponent (C ∩ B) D)
    (hB : ∀ x ∈ B, ∃ E : Set (Fin n → K), x ∈ E ∧ IsDefinableComponent B E) :
    IsDefinableComponent B D := by
  obtain ⟨x, hx⟩ := hD.2.1.1
  obtain ⟨E, hxE, hE⟩ := hB x (hD.1 hx).2
  have hEC := hC.2.2 E (hE.1.trans hBA) hE.2.1 ⟨x, (hD.1 hx).1, hxE⟩
  have hED := hD.2.2 E (fun y hy => ⟨hEC hy, hE.1 hy⟩) hE.2.1 ⟨x, hx, hxE⟩
  have hDE := hE.2.2 D (hD.1.trans inter_subset_right) hD.2.1 ⟨x, hxE, hx⟩
  exact (subset_antisymm hED hDE : E = D) ▸ hE

end RealAlgebraicSets
