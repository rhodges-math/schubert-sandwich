import SchubertSandwich.SchubertIntersections.FieldFlagTopology
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Analytic openness of pivot big cells

The complement conditions of a carried pivot big cell are nonvanishing
determinant conditions on its unitary representatives.

## Main results

* `continuous_bigCellBlock` gives continuity of the matrix used in a pivot minor.
* `isOpen_setOf_inBigCell` proves that each pivot big cell is analytically open.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

universe u

/-- Replacing the final columns by fixed coordinate vectors is continuous. -/
theorem continuous_bigCellBlock {R : Type u} [CommRing R] [TopologicalSpace R]
    {n : ℕ} (v : Equiv.Perm (Fin n)) (j : ℕ) :
    Continuous (bigCellBlock (A := R) v j) := by
  apply continuous_matrix
  intro r c
  by_cases hc : c.val < j
  · simpa only [bigCellBlock, Matrix.of_apply, hc, ite_true, id_eq] using
      (continuous_id : Continuous (id : Matrix (Fin n) (Fin n) R → _)).matrix_elem r c
  · simpa only [bigCellBlock, Matrix.of_apply, hc, ite_false] using
      (continuous_const : Continuous (fun _ : Matrix (Fin n) (Fin n) R =>
        (Pi.single (v c) (1 : R) : Fin n → R) r))

/-- Each pivot big cell is open in the analytic topology on complex coordinate flags. -/
theorem isOpen_setOf_inBigCell {n : ℕ} (v : Equiv.Perm (Fin n)) :
    IsOpen {P : CoordinateFlag ℂ n | InBigCell v P} := by
  apply (isOpenQuotientMap_matrixFlag_unitary n).isQuotientMap.isCoinducing.isOpen_preimage.mp
  change IsOpen {U : Matrix.unitaryGroup (Fin n) ℂ |
    InBigCell v (matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.UnitaryGroup.det_isUnit U))}
  simp only [inBigCell_matrixFlag_iff, isUnit_iff_ne_zero, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_ne.preimage
    (((continuous_bigCellBlock v j.val).comp continuous_subtype_val).matrix_det)

end SchubertIntersections
