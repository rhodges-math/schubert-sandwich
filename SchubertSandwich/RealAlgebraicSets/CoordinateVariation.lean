import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Variation of a Euclidean coordinate -/

namespace RealAlgebraicSets

open Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- The variation of any coordinate is bounded by the Euclidean path length. -/
theorem eVariationOn_euclidean_coord_le {α : Type*} [LinearOrder α]
    (path : α → EuclideanSpace ℝ ι) (s : Set α) (j : ι) :
    eVariationOn (fun t => path t j) s ≤ eVariationOn path s := by
  have hLip : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι => x j) := by
    intro x y
    simp only [ENNReal.coe_one, one_mul, edist_eq_enorm_sub]
    exact PiLp.enorm_apply_le (x - y) j
  simpa only [Function.comp_def, ENNReal.coe_one, one_mul] using
    hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ path s)

end RealAlgebraicSets
