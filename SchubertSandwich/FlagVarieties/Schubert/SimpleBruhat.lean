import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentTranspositions
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.Ring

/-!
# Signed adjacent Bruhat matrices

Three transvections insert the block `[[t,-1],[1,0]]` at an adjacent pair.
The resulting matrix has determinant one over every commutative ring.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped Classical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The signed adjacent Bruhat representative with active block `[[t,-1],[1,0]]`. -/
def simpleBruhatMatrix (a : AdjacentPosition n) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection a.left a.right (t - 1) * Matrix.transvection a.right a.left 1 *
    Matrix.transvection a.left a.right (-1)

/-- The signed adjacent Bruhat representative has determinant one. -/
@[simp] theorem det_simpleBruhatMatrix (a : AdjacentPosition n) (t : R) :
    (simpleBruhatMatrix a t).det = 1 := by
  simp only [simpleBruhatMatrix, Matrix.det_mul,
    Matrix.det_transvection_of_ne a.left a.right a.left_ne_right,
    Matrix.det_transvection_of_ne a.right a.left a.left_ne_right.symm, mul_one]

/-- Left multiplication replaces the first active row by `t` times it minus its neighbor. -/
theorem simpleBruhat_mul_left {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix (Fin n) κ R) (k : κ) :
    (simpleBruhatMatrix a t * M) a.left k = t * M a.left k - M a.right k := by
  simp [simpleBruhatMatrix, Matrix.mul_assoc, a.left_ne_right, a.left_ne_right.symm]
  ring

/-- Left multiplication moves the first active row to the second active row. -/
theorem simpleBruhat_mul_right {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix (Fin n) κ R) (k : κ) :
    (simpleBruhatMatrix a t * M) a.right k = M a.left k := by
  simp [simpleBruhatMatrix, Matrix.mul_assoc, a.left_ne_right.symm]

/-- Left multiplication preserves every row outside the adjacent pair. -/
theorem simpleBruhat_mul_other {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix (Fin n) κ R) (i : Fin n) (k : κ)
    (hi : i ≠ a.left) (hj : i ≠ a.right) :
    (simpleBruhatMatrix a t * M) i k = M i k := by
  simp [simpleBruhatMatrix, Matrix.mul_assoc, hi, hj]

/-- Right multiplication combines the two active columns into the first active column. -/
theorem mul_simpleBruhat_left {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix κ (Fin n) R) (k : κ) :
    (M * simpleBruhatMatrix a t) k a.left = t * M k a.left + M k a.right := by
  simp [simpleBruhatMatrix, ← Matrix.mul_assoc, a.left_ne_right]
  ring

/-- Right multiplication negates the first active column into the second active column. -/
theorem mul_simpleBruhat_right {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix κ (Fin n) R) (k : κ) :
    (M * simpleBruhatMatrix a t) k a.right = -M k a.left := by
  simp [simpleBruhatMatrix, ← Matrix.mul_assoc, a.left_ne_right, a.left_ne_right.symm]
  ring

/-- Right multiplication preserves every column outside the adjacent pair. -/
theorem mul_simpleBruhat_other {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix κ (Fin n) R) (i : Fin n) (k : κ)
    (hi : i ≠ a.left) (hj : i ≠ a.right) :
    (M * simpleBruhatMatrix a t) k i = M k i := by
  simp [simpleBruhatMatrix, ← Matrix.mul_assoc, hi, hj]

/-- The affine parameter is an upper transvection preceding the signed adjacent swap. -/
theorem simpleBruhat_eq_transvection (a : AdjacentPosition n) (t : R) :
    simpleBruhatMatrix a t =
      Matrix.transvection a.left a.right t * simpleBruhatMatrix a (0 : R) := by
  simp only [simpleBruhatMatrix, ← Matrix.mul_assoc]
  rw [Matrix.transvection_mul_transvection_same a.left a.right a.left_ne_right]
  simp only [sub_eq_add_neg, zero_add]

/-- The determinant-one signed representative as a general-linear group element. -/
def simpleBruhatUnit (a : AdjacentPosition n) (t : R) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  Matrix.GeneralLinearGroup.mk'' (simpleBruhatMatrix a t)
    (by rw [det_simpleBruhatMatrix]; exact isUnit_one)

/-- Forgetting invertibility recovers the signed Bruhat matrix. -/
@[simp] theorem coe_simpleBruhatUnit (a : AdjacentPosition n) (t : R) :
    (simpleBruhatUnit a t : Matrix (Fin n) (Fin n) R) = simpleBruhatMatrix a t := rfl

/-- The inverse signed Bruhat matrix with active block `[[0,1],[-1,t]]`. -/
def simpleBruhatInverse (a : AdjacentPosition n) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection a.left a.right 1 * Matrix.transvection a.right a.left (-1) *
    Matrix.transvection a.left a.right (1 - t)

/-- The inverse sends the second active row to the first active row. -/
theorem simpleBruhatInverse_mul_left {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix (Fin n) κ R) (k : κ) :
    (simpleBruhatInverse a t * M) a.left k = M a.right k := by
  simp [simpleBruhatInverse, Matrix.mul_assoc, a.left_ne_right, a.left_ne_right.symm]
  ring

/-- The inverse replaces the second active row by `t` times it minus the first row. -/
theorem simpleBruhatInverse_mul_right {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix (Fin n) κ R) (k : κ) :
    (simpleBruhatInverse a t * M) a.right k = t * M a.right k - M a.left k := by
  simp [simpleBruhatInverse, Matrix.mul_assoc, a.left_ne_right.symm]
  ring

/-- The inverse preserves every row outside the adjacent pair. -/
theorem simpleBruhatInverse_mul_other {κ : Type*} (a : AdjacentPosition n) (t : R)
    (M : Matrix (Fin n) κ R) (i : Fin n) (k : κ)
    (hi : i ≠ a.left) (hj : i ≠ a.right) :
    (simpleBruhatInverse a t * M) i k = M i k := by
  simp [simpleBruhatInverse, Matrix.mul_assoc, hi, hj]

/-- The explicit inverse cancels the signed Bruhat representative on the left. -/
theorem simpleBruhatInverse_mul (a : AdjacentPosition n) (t : R) :
    simpleBruhatInverse a t * simpleBruhatMatrix a t = 1 := by
  have haction (M : Matrix (Fin n) (Fin n) R) :
      simpleBruhatInverse a t * (simpleBruhatMatrix a t * M) = M := by
    ext i j
    by_cases hi : i = a.left
    · subst i
      rw [simpleBruhatInverse_mul_left, simpleBruhat_mul_right]
    · by_cases hj : i = a.right
      · subst i
        rw [simpleBruhatInverse_mul_right, simpleBruhat_mul_right, simpleBruhat_mul_left]
        ring
      · rw [simpleBruhatInverse_mul_other a t _ i j hi hj,
          simpleBruhat_mul_other a t M i j hi hj]
  simpa only [Matrix.mul_one] using haction 1

/-- The matrix inverse is the explicit signed adjacent inverse matrix. -/
@[simp] theorem simpleBruhatMatrix_inv (a : AdjacentPosition n) (t : R) :
    (simpleBruhatMatrix a t)⁻¹ = simpleBruhatInverse a t := by
  have hcancel : simpleBruhatMatrix a t * (simpleBruhatMatrix a t)⁻¹ = 1 := by
    have hunit := (simpleBruhatUnit a t).val_inv
    change (simpleBruhatUnit a t : Matrix (Fin n) (Fin n) R) *
      ((simpleBruhatUnit a t)⁻¹ : Matrix (Fin n) (Fin n) R) = 1 at hunit
    simpa only [Matrix.coe_units_inv, coe_simpleBruhatUnit] using hunit
  calc
    (simpleBruhatMatrix a t)⁻¹ =
        (simpleBruhatInverse a t * simpleBruhatMatrix a t) *
          (simpleBruhatMatrix a t)⁻¹ := by
      rw [simpleBruhatInverse_mul, Matrix.one_mul]
    _ = simpleBruhatInverse a t := by
      rw [Matrix.mul_assoc, hcancel, Matrix.mul_one]

end SchubertIntersections
