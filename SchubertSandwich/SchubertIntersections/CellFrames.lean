import SchubertSandwich.FlagVarieties.Schubert.BorelUnits
import SchubertSandwich.SchubertIntersections.SchubertBoundaries

/-!
# Invertible frames of affine Schubert cells

The normalized cell representative is an invertible matrix. Equality of its
translated flags is equivalent to upper triangularity of the intervening frame.
This supplies the two Borel factors in the open-incidence coordinates.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The normalized cell representative as an element of the general linear group. -/
def cellFrame (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  Matrix.GeneralLinearGroup.mk'' (cellMatrix w x) (cellMatrix_isUnit_det w x)

/-- Forgetting invertibility recovers the original normalized cell matrix. -/
@[simp] theorem coe_cellFrame (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) :
    (cellFrame w x : Matrix (Fin n) (Fin n) R) = cellMatrix w x := rfl

/-- Normalized cell representatives vary continuously in the general linear group. -/
theorem continuous_cellFrame (w : Equiv.Perm (Fin n)) :
    Continuous (cellFrame (R := ℂ) w) :=
  continuous_matrixUnits_of_continuous _ (continuous_cellMatrix w) (cellMatrix_isUnit_det w)

/-- The flag of the invertible cell frame is the original cell flag. -/
@[simp] theorem matrixFlag_cellFrame (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) :
    matrixFlag (cellMatrix w x) (cellMatrix_isUnit_det w x) = cellFlag w x := rfl

/-- Transport of a frame flag agrees with multiplication in the general linear group. -/
theorem matrixFlag_units_transport (g a : Matrix.GeneralLinearGroup (Fin n) R) :
    (matrixFlag (a : Matrix (Fin n) (Fin n) R)
      ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit)).transport
        ((g : Matrix (Fin n) (Fin n) R).toLinearEquiv' g.isUnit.invertible) =
      matrixFlag ((g * a : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R)
        ((Matrix.isUnit_iff_isUnit_det _).mp (g * a).isUnit) := by
  exact matrixFlag_transport _ _ _ _ _ rfl

/-- An inverse-translated frame flag equals another frame flag precisely when the
relative matrix is upper triangular. -/
theorem matrixFlag_units_inv_transport_eq_iff
    (g a b : Matrix.GeneralLinearGroup (Fin n) R) :
    (matrixFlag (a : Matrix (Fin n) (Fin n) R)
      ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit)).transport
        (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R).toLinearEquiv' (g⁻¹).isUnit.invertible) =
      matrixFlag (b : Matrix (Fin n) (Fin n) R)
        ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit) ↔
      ((a⁻¹ * g * b : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R).IsUpperTriangular := by
  rw [matrixFlag_units_transport, matrixFlag_eq_iff]
  have heq : (g⁻¹ * a)⁻¹ * b = a⁻¹ * g * b := by simp
  simp only [← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.coe_mul,
    heq]

/-- In cell coordinates, incidence is exactly upper triangularity of the relative frame. -/
theorem cellFlag_inv_transport_eq_iff (u v : Equiv.Perm (Fin n))
    (x : CellIndex u → R) (y : CellIndex v → R)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (cellFlag u x).transport
        (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R).toLinearEquiv' (g⁻¹).isUnit.invertible) =
      cellFlag v y ↔
      (((cellFrame u x)⁻¹ * g * cellFrame v y : Matrix.GeneralLinearGroup (Fin n) R) :
        Matrix (Fin n) (Fin n) R).IsUpperTriangular :=
  matrixFlag_units_inv_transport_eq_iff g (cellFrame u x) (cellFrame v y)

/-- The explicit cell/Borel formula always gives an incident pair of flags. -/
theorem cellFlag_inv_transport_frame_mul (u v : Equiv.Perm (Fin n))
    (x : CellIndex u → R) (y : CellIndex v → R) (b : UpperUnits n R) :
    let g := cellFrame u x * b.val * (cellFrame v y)⁻¹
    (cellFlag u x).transport
        (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R).toLinearEquiv' (g⁻¹).isUnit.invertible) =
      cellFlag v y := by
  apply (cellFlag_inv_transport_eq_iff u v x y _).mpr
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using b.prop

end SchubertIntersections
