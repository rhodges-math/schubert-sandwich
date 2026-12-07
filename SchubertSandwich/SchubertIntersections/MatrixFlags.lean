import SchubertSandwich.SchubertIntersections.FieldFlagTopology
import SchubertSandwich.SchubertIntersections.OrthonormalFrames
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Flags of invertible coordinate matrices

The columns of an invertible matrix form a basis. In complex coordinates they
give an independent Euclidean frame, which can be orthonormalized continuously.

## Main definitions

* `columnBasis` is the basis of columns of an invertible matrix.
* `columnFrame` regards these columns as an independent Euclidean frame.

## Main results

* `continuous_columnFrame` gives continuous dependence of the Euclidean frame.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry FlagVarieties FlagVarieties.Foundations

universe u

/-- The columns of an invertible matrix, as an ordered basis. -/
def columnBasis {R : Type u} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) : Module.Basis (Fin n) R (Fin n → R) :=
  (Pi.basisFun R (Fin n)).map
    ((g : Matrix (Fin n) (Fin n) R).toLinearEquiv' g.isUnit.invertible)

/-- The vectors of the column basis are the columns of the matrix. -/
theorem columnBasis_apply {R : Type u} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (i : Fin n) :
    columnBasis g i = (g : Matrix (Fin n) (Fin n) R).col i := by
  simp only [columnBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change ((g : Matrix (Fin n) (Fin n) R).toLinearEquiv' g.isUnit.invertible).toLinearMap
    (Pi.single i 1) = _
  rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]

/-- The flag of the column basis is the image of the coordinate flag. -/
theorem columnBasis_flag {R : Type u} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (j : Fin (n + 1)) :
    (columnBasis g).flag j =
      (stdSpan R n j.val).map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) R)) := by
  rw [columnBasis, Module.Basis.flag_map, Matrix.toLinearEquiv'_apply]
  rfl

/-- The coordinate matrix flag corresponds to the complete flag of its column basis. -/
theorem toFieldFlag_matrixFlag {K : Type u} [Field K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    RingFlag.toFieldFlag (matrixFlag (g : Matrix (Fin n) (Fin n) K)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) =
      CompleteFlag.ofBasis (columnBasis g) := by
  apply CompleteFlag.ext
  intro j
  rw [RingFlag.toFieldFlag_step, matrixFlag_step, ← columnBasis_flag]
  rfl

/-- The columns of an invertible matrix, viewed as an independent Euclidean frame. -/
def columnFrame {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) 𝕜) :
    {f : Fin n → EuclideanSpace 𝕜 (Fin n) // LinearIndependent 𝕜 f} :=
  ⟨fun j => (EuclideanSpace.equiv (Fin n) 𝕜).symm ((g : Matrix (Fin n) (Fin n) 𝕜).col j), by
    let L := (EuclideanSpace.equiv (Fin n) 𝕜).symm.toLinearEquiv
    exact (Matrix.linearIndependent_cols_of_det_ne_zero g.det_ne_zero).map' L.toLinearMap
      (LinearMap.ker_eq_bot.mpr L.injective)⟩

/-- Each vector of the Euclidean column frame is the corresponding matrix column. -/
theorem columnFrame_apply {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) 𝕜) (j : Fin n) :
    (columnFrame g).val j =
      (EuclideanSpace.equiv (Fin n) 𝕜).symm ((g : Matrix (Fin n) (Fin n) 𝕜).col j) := rfl

/-- The independent Euclidean frame of columns depends continuously on an invertible matrix. -/
theorem continuous_columnFrame {𝕜 : Type u} [RCLike 𝕜] (n : ℕ) :
    Continuous (columnFrame (𝕜 := 𝕜) (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  apply (EuclideanSpace.equiv (Fin n) 𝕜).symm.continuous.comp
  exact continuous_pi fun i => Units.continuous_val.matrix_elem i j

end SchubertIntersections
