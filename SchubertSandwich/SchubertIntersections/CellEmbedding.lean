import SchubertSandwich.SchubertIntersections.PivotNormalization
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Affine Schubert cells in the analytic flag topology

The inverse cell coordinates are entries of the adapted pivot frame.
Continuity of that frame therefore makes the normalized affine cell map a
topological embedding, identifying its image with complex affine space.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- The adapted matrix of a cell flag is its normalized cell representative. -/
theorem bigCellMatrix_cellFlag {R : Type*} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) :
    bigCellMatrix (cellFlag_inBigCell w x) = cellMatrix w x :=
  bigCellMatrix_eq_of_perm_mul (cellFlag_inBigCell w x)
    (cellLower_isLowerUnitriangular w x) rfl

/-- Regard a normalized cell flag as a point of its pivot big cell. -/
def cellBigCellPoint {n : ℕ} (w : Equiv.Perm (Fin n)) (x : CellIndex w → ℂ) :
    {P : CoordinateFlag ℂ n // InBigCell w P} :=
  ⟨cellFlag w x, cellFlag_inBigCell w x⟩

/-- The affine cell map into its pivot big cell is continuous. -/
theorem continuous_cellBigCellPoint {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Continuous (cellBigCellPoint w) :=
  (continuous_cellFlag w).subtype_mk _

/-- Read the inversion entries of the adapted frame on the entire pivot big cell. -/
def pivotCellCoordinates {n : ℕ} (w : Equiv.Perm (Fin n))
    (P : {P : CoordinateFlag ℂ n // InBigCell w P}) : CellIndex w → ℂ :=
  fun p => bigCellMatrix P.prop (w p.val.2) p.val.1

/-- The extracted inversion entries vary continuously throughout the pivot big cell. -/
theorem continuous_pivotCellCoordinates {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Continuous (pivotCellCoordinates w) := by
  apply continuous_pi
  intro p
  exact (continuous_bigCellMatrix w).matrix_elem (w p.val.2) p.val.1

/-- Extraction of inversion entries is a left inverse on the affine Schubert cell. -/
theorem pivotCellCoordinates_leftInverse {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Function.LeftInverse (pivotCellCoordinates w) (cellBigCellPoint w) := by
  intro x
  funext p
  change bigCellMatrix (cellFlag_inBigCell w x) (w p.val.2) p.val.1 = x p
  rw [bigCellMatrix_cellFlag, cellMatrix_coordinate]

/-- The affine Schubert cell embeds in its analytic pivot big cell. -/
theorem isEmbedding_cellBigCellPoint {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Topology.IsEmbedding (cellBigCellPoint w) :=
  (pivotCellCoordinates_leftInverse w).isEmbedding
    (continuous_pivotCellCoordinates w) (continuous_cellBigCellPoint w)

/-- The affine Schubert cell embeds in the compact analytic flag space. -/
theorem isEmbedding_cellFlag {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Topology.IsEmbedding (cellFlag (R := ℂ) w) :=
  Topology.IsEmbedding.subtypeVal.comp (isEmbedding_cellBigCellPoint w)


end SchubertIntersections
