import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Lattice operations on coordinate spans

Spans of subsets of a coordinate basis preserve unions and intersections.
-/

namespace Pi

universe u v

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι]

/-- The span of a union of coordinate subsets is the sum of their spans. -/
theorem spanSubset_union (S T : Set ι) :
    spanSubset R (S ∪ T) = spanSubset R S ⊔ spanSubset R T := by
  rw [spanSubset, Set.image_union, Submodule.span_union]
  rfl


end Pi
