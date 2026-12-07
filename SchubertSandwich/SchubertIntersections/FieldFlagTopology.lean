import SchubertSandwich.SchubertIntersections.CompactFlags
import SchubertSandwich.FlagVarieties.Charts.BigCellPoints

/-!
# Topology on field-valued coordinate flags

The equivalence between ring flags over the complex numbers and complete
subspace flags transports the compact Hausdorff topology to coordinate flags.
The unitary matrix flag map is continuous in this topology.

## Main definitions

* `coordinateFlagTopology` is the topology on complex coordinate flags.
* `fieldFlagHomeomorph` is the homeomorphism to complete subspace flags.

## Main results

* `continuous_matrixFlag_unitary` gives continuity of the unitary frame projection.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry FlagVarieties FlagVarieties.Foundations

/-- The topology on complex coordinate flags from their complete subspace flags. -/
instance coordinateFlagTopology (n : ℕ) : TopologicalSpace (CoordinateFlag ℂ n) :=
  TopologicalSpace.induced (RingFlag.fieldEquiv (K := ℂ) (n := n)) inferInstance

/-- Coordinate flags and complete subspace flags are homeomorphic over the complex numbers. -/
def fieldFlagHomeomorph (n : ℕ) : CoordinateFlag ℂ n ≃ₜ CompleteFlag ℂ n :=
  (RingFlag.fieldEquiv (K := ℂ) (n := n)).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The complex coordinate flag space is compact. -/
instance coordinateFlagCompactSpace (n : ℕ) : CompactSpace (CoordinateFlag ℂ n) :=
  (fieldFlagHomeomorph n).symm.compactSpace

/-- The complex coordinate flag space is Hausdorff. -/
instance coordinateFlagT2Space (n : ℕ) : T2Space (CoordinateFlag ℂ n) :=
  (fieldFlagHomeomorph n).isEmbedding.t2Space

/-- The coordinate flag of a unitary matrix corresponds to its complete flag of initial spans. -/
theorem toFieldFlag_matrix_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    RingFlag.toFieldFlag (matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.UnitaryGroup.det_isUnit U)) = unitaryFlag U := by
  apply CompleteFlag.ext
  intro j
  rw [RingFlag.toFieldFlag_step, matrixFlag_step, ← unitaryFlag_stepNat,
    CompleteFlag.stepNat_fin]

/-- Sending a unitary matrix to its coordinate flag is continuous. -/
theorem continuous_matrixFlag_unitary (n : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      matrixFlag (U : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit U)) := by
  have h := (fieldFlagHomeomorph n).symm.continuous.comp (continuous_unitaryFlag n)
  apply h.congr
  intro U
  apply (fieldFlagHomeomorph n).injective
  change unitaryFlag U = RingFlag.toFieldFlag _
  exact (toFieldFlag_matrix_unitary U).symm

/-- The unitary coordinate flag projection is an open quotient map. -/
theorem isOpenQuotientMap_matrixFlag_unitary (n : ℕ) :
    IsOpenQuotientMap (fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      matrixFlag (U : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit U)) := by
  have heq : (fieldFlagHomeomorph n).symm ∘ unitaryFlag =
      fun U : Matrix.unitaryGroup (Fin n) ℂ =>
        matrixFlag (U : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit U) := by
    funext U
    apply (fieldFlagHomeomorph n).injective
    change unitaryFlag U = RingFlag.toFieldFlag _
    exact (toFieldFlag_matrix_unitary U).symm
  rw [← heq]
  exact (fieldFlagHomeomorph n).symm.isOpenQuotientMap.comp
    (isOpenQuotientMap_unitaryFlag n)

end SchubertIntersections
