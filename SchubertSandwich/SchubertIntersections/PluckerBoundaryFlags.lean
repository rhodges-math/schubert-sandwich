import SchubertSandwich.SchubertIntersections.MatrixFlagContinuity
import SchubertSandwich.SchubertIntersections.PluckerBoundarySmooth

/-! # The transverse affine family in a flag chart

Its frame is a permutation times a lower unitriangular matrix. Consequently the
ambient pivot chart recovers that exact matrix, and uniqueness holds for the flags
themselves over every commutative coefficient ring.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The invertible frame of the transverse affine family. -/
def pluckerBoundaryFrame (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (x : CellIndex y → R) (t : R) : Matrix (Fin n) (Fin n) R :=
  cellMatrix y x * Matrix.transvection q p t

/-- The transverse frame commutes with every change of coefficient ring. -/
theorem map_pluckerBoundaryFrame {S : Type*} [CommRing S] (f : R →+* S)
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (x : CellIndex y → R) (t : R) :
    (pluckerBoundaryFrame y p q x t).map f =
      pluckerBoundaryFrame y p q (fun i => f (x i)) (f t) := by
  have ht : (Matrix.transvection q p t).map f = Matrix.transvection q p (f t) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, map_add]
    split_ifs <;> simp only [map_one, map_zero]
  rw [pluckerBoundaryFrame, Matrix.map_mul (f := f), map_cellMatrix, ht]
  rfl

/-- The transverse frame is the permutation times its normalized lower matrix. -/
theorem pluckerBoundaryFrame_eq_perm (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (x : CellIndex y → R) (t : R) :
    pluckerBoundaryFrame y p q x t = permMatrix n y * pluckerBoundaryLower y p q x t := by
  exact Matrix.mul_assoc _ _ _

/-- Every frame in the transverse family is invertible. -/
theorem pluckerBoundaryFrame_isUnit_det (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (x : CellIndex y → R) (t : R) :
    IsUnit (pluckerBoundaryFrame y p q x t).det := by
  simp only [pluckerBoundaryFrame, Matrix.det_mul,
    Matrix.det_transvection_of_ne q p (ne_of_gt hpq), mul_one]
  exact cellMatrix_isUnit_det y x

/-- The flag determined by the transverse cell coordinates and their extra parameter. -/
noncomputable def pluckerBoundaryFlag (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (x : CellIndex y → R) (t : R) : CoordinateFlag R n :=
  matrixFlag (pluckerBoundaryFrame y p q x t) (pluckerBoundaryFrame_isUnit_det y p q hpq x t)

/-- The same flag is represented by its normalized lower matrix in the pivot chart. -/
theorem pluckerBoundaryFlag_eq_perm (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (x : CellIndex y → R) (t : R) :
    pluckerBoundaryFlag y p q hpq x t =
      matrixFlag (permMatrix n y * pluckerBoundaryLower y p q x t)
        (isUnit_det_perm_mul y (pluckerBoundaryLower_unitriangular y p q hpq x t)) := by
  exact matrixFlag_congr' (pluckerBoundaryFrame_eq_perm y p q x t)

/-- Every flag of the transverse family lies in the starting permutation's pivot chart. -/
theorem pluckerBoundaryFlag_inBigCell (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (x : CellIndex y → R) (t : R) :
    InBigCell y (pluckerBoundaryFlag y p q hpq x t) := by
  rw [pluckerBoundaryFlag_eq_perm]
  exact inBigCell_matrixFlag_perm_mul y
    (pluckerBoundaryLower_unitriangular y p q hpq x t)

/-- The pivot chart returns exactly the transverse frame, over any coefficient ring. -/
theorem pluckerBoundaryFlag_bigCellMatrix (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (x : CellIndex y → R) (t : R) :
    bigCellMatrix (pluckerBoundaryFlag_inBigCell y p q hpq x t) =
      pluckerBoundaryFrame y p q x t := by
  have h := bigCellMatrix_eq_of_perm_mul (pluckerBoundaryFlag_inBigCell y p q hpq x t)
    (pluckerBoundaryLower_unitriangular y p q hpq x t)
    (pluckerBoundaryFlag_eq_perm y p q hpq x t).symm
  exact h.trans (pluckerBoundaryFrame_eq_perm y p q x t).symm

/-- The boundary cell and the transverse parameter are uniquely determined by the resulting flag. -/
theorem pluckerBoundaryFlag_injective (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (hy : y p < y q) :
    Function.Injective
      (fun z : (CellIndex y → R) × R => pluckerBoundaryFlag y p q hpq z.1 z.2) := by
  intro first second heq
  apply pluckerBoundaryLower_injective y p q hy
  apply perm_mul_eq_of_matrixFlag_eq y
    (pluckerBoundaryLower_unitriangular y p q hpq first.1 first.2)
    (pluckerBoundaryLower_unitriangular y p q hpq second.1 second.2)
  exact (pluckerBoundaryFlag_eq_perm y p q hpq first.1 first.2).symm.trans
    (heq.trans (pluckerBoundaryFlag_eq_perm y p q hpq second.1 second.2))

end SchubertIntersections
