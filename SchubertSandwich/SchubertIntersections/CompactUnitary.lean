import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Compactness of finite unitary matrix groups

Unitary matrices form a closed set and each entry has norm at most one.
They therefore lie in a compact product of complex closed balls.

## Main results

* `isCompact_unitaryGroup` gives compactness in the usual matrix topology.
-/

namespace SchubertIntersections

universe u

/-- The finite unitary matrix group is compact in the product matrix topology. -/
theorem isCompact_unitaryGroup {ι : Type u} [Fintype ι] [DecidableEq ι] :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  have hcompact : IsCompact
      (Set.pi Set.univ fun _ : ι => Set.pi Set.univ fun _ : ι =>
        Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hclosed : IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) :=
    isClosed_unitary
  apply hcompact.of_isClosed_subset hclosed
  intro U hU i _ j _
  simpa only [Metric.mem_closedBall, dist_zero_right]
    using entry_norm_bound_of_unitary hU i j


/-- The topology on a finite unitary matrix group is compact. -/
instance unitaryGroupCompactSpace {ι : Type u} [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

/-- The unitary group carries the Borel measurable structure of its usual topology. -/
noncomputable instance unitaryGroupMeasurableSpace {ι : Type u} [Fintype ι] [DecidableEq ι] :
    MeasurableSpace (Matrix.unitaryGroup ι ℂ) := borel _

/-- The unitary measurable structure is precisely its Borel structure. -/
instance unitaryGroupBorelSpace {ι : Type u} [Fintype ι] [DecidableEq ι] :
    BorelSpace (Matrix.unitaryGroup ι ℂ) := ⟨rfl⟩

/-- Finite unitary groups are second countable in their usual matrix topology. -/
instance unitaryGroupSecondCountableTopology {ι : Type u} [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) := by
  have : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
    (fun U : Matrix.unitaryGroup ι ℂ => (U : Matrix ι ι ℂ))).secondCountableTopology

end SchubertIntersections
