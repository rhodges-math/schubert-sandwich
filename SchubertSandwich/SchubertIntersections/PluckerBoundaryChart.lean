import SchubertSandwich.SchubertIntersections.PluckerBoundaryCells
import SchubertSandwich.SchubertIntersections.CellEmbedding

/-! # Coordinates of the transverse family in its open Bruhat cell

At a nonzero transverse parameter, the existing rational pivot normalizer recovers
the coordinates in the exchanged cell. These coordinates are complex smooth because
all pivot blocks are invertible there.
-/

namespace SchubertIntersections

open FlagVarieties Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

/-- Read the exchanged cell's inversion coordinates from the transverse frame. -/
def pluckerBoundaryCellCoordinates {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (z : (CellIndex y → ℂ) × ℂ) : CellIndex (y * Equiv.swap p q) → ℂ :=
  fun i => pivotNormalizedMatrix (y * Equiv.swap p q)
    (pluckerBoundaryFrame y p q z.1 z.2) ((y * Equiv.swap p q) i.val.2) i.val.1

attribute [local irreducible] cellFlag pluckerBoundaryFlag pivotNormalizedMatrix cellMatrix

/-- At a nonzero parameter, normalization returns the unique coordinates of the same flag. -/
theorem cellFlag_pluckerBoundaryCellCoordinates {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) (hy : y p < y q)
    (z : (CellIndex y → ℂ) × ℂ) (ht : z.2 ≠ 0) :
    cellFlag (y * Equiv.swap p q) (pluckerBoundaryCellCoordinates y p q z) =
      pluckerBoundaryFlag y p q hpq z.1 z.2 := by
  obtain ⟨a, ha⟩ := pluckerBoundaryFlag_mem_cell_of_isUnit y p q hpq hy z.1
    (isUnit_iff_ne_zero.mpr ht)
  have hP : InBigCell (y * Equiv.swap p q) (pluckerBoundaryFlag y p q hpq z.1 z.2) :=
    ha ▸ cellFlag_inBigCell _ a
  have hn : pivotNormalizedMatrix (y * Equiv.swap p q)
      (pluckerBoundaryFrame y p q z.1 z.2) = cellMatrix (y * Equiv.swap p q) a := by
    have hnormal : bigCellMatrix hP = cellMatrix (y * Equiv.swap p q) a := by
      have hpoints :
          (⟨pluckerBoundaryFlag y p q hpq z.1 z.2, hP⟩ :
            {P : CoordinateFlag ℂ n // InBigCell (y * Equiv.swap p q) P}) =
          ⟨cellFlag (y * Equiv.swap p q) a, cellFlag_inBigCell _ a⟩ :=
        Subtype.ext ha.symm
      exact (congrArg (fun P : {P : CoordinateFlag ℂ n //
          InBigCell (y * Equiv.swap p q) P} => bigCellMatrix P.prop) hpoints).trans
        (bigCellMatrix_cellFlag (R := ℂ) (y * Equiv.swap p q) a)
    unfold pluckerBoundaryFlag at hP hnormal
    exact (pivotNormalizedMatrix_eq_bigCellMatrix (y * Equiv.swap p q)
      (pluckerBoundaryFrame y p q z.1 z.2)
      (pluckerBoundaryFrame_isUnit_det y p q hpq z.1 z.2) hP).trans hnormal
  have hcoords : pluckerBoundaryCellCoordinates y p q z = a := by
    funext i
    exact (congrFun (congrFun hn ((y * Equiv.swap p q) i.val.2)) i.val.1).trans
      (cellMatrix_coordinate (y * Equiv.swap p q) a i)
  exact (congrArg (cellFlag (y * Equiv.swap p q)) hcoords).trans ha

/-- Every entry of the transverse frame is complex smooth in its affine parameters. -/
theorem contDiff_pluckerBoundaryFrame_entry {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q r c : Fin n) (k : WithTop ℕ∞) :
    ContDiff ℂ k (fun z : (CellIndex y → ℂ) × ℂ => pluckerBoundaryFrame y p q z.1 z.2 r c) := by
  simp only [pluckerBoundaryFrame_eq_perm, Matrix.mul_apply]
  apply ContDiff.sum
  intro j _
  have hentry : ContDiff ℂ k (fun M : Matrix (Fin n) (Fin n) ℂ => M j c) :=
    ((Matrix.entryLinearMap (R := ℂ) ℂ j c :
      Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap).contDiff
  exact contDiff_const.mul (hentry.comp (contDiff_pluckerBoundaryLower y p q k))

/-- The exchanged cell coordinates are complex smooth at every nonzero transverse parameter. -/
theorem contDiffAt_pluckerBoundaryCoords {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) (hy : y p < y q) (k : WithTop ℕ∞)
    (z : (CellIndex y → ℂ) × ℂ) (ht : z.2 ≠ 0) :
    ContDiffAt ℂ k (pluckerBoundaryCellCoordinates y p q) z := by
  obtain ⟨a, ha⟩ := pluckerBoundaryFlag_mem_cell_of_isUnit y p q hpq hy z.1
    (isUnit_iff_ne_zero.mpr ht)
  have hP : InBigCell (y * Equiv.swap p q) (pluckerBoundaryFlag y p q hpq z.1 z.2) :=
    ha ▸ cellFlag_inBigCell _ a
  unfold pluckerBoundaryFlag at hP
  have hB := (inBigCell_matrixFlag_iff (y * Equiv.swap p q)
    (pluckerBoundaryFrame y p q z.1 z.2)
      (pluckerBoundaryFrame_isUnit_det y p q hpq z.1 z.2)).mp hP
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pivotNormalizedMatrix_entry
  · intro r c
    exact (contDiff_pluckerBoundaryFrame_entry y p q r c k).contDiffAt
  · intro c
    exact hB ⟨c.val + 1, by omega⟩

end

end SchubertIntersections
