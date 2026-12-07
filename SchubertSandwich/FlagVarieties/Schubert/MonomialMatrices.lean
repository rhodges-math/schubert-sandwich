import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.Ring

/-! # Permutation matrices with invertible column weights

These concrete matrices keep the permutation and its column weights explicit.
Their multiplication and transvection transport record all signs in signed words.
-/

namespace SchubertIntersections

open scoped Classical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix sending the `j`-th basis vector to `d j` times the `w j`-th basis vector. -/
def monomialMatrix (w : Equiv.Perm (Fin n)) (d : Fin n → Rˣ) :
    Matrix (Fin n) (Fin n) R := fun i j => if w j = i then (d j : R) else 0

/-- Right multiplication permutes and scales the columns by their recorded weights. -/
theorem mul_monomialMatrix (w : Equiv.Perm (Fin n)) (d : Fin n → Rˣ)
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * monomialMatrix w d) i j = M i (w j) * (d j : R) := by
  simp [Matrix.mul_apply, monomialMatrix, mul_ite]

/-- Multiplication composes permutations and transports the column weights. -/
theorem monomialMatrix_mul_monomial (w v : Equiv.Perm (Fin n))
    (d e : Fin n → Rˣ) :
    monomialMatrix w d * monomialMatrix v e =
      monomialMatrix (v.trans w) (fun j => d (v j) * e j) := by
  ext i j
  rw [mul_monomialMatrix]
  simp only [monomialMatrix, Equiv.trans_apply, Units.val_mul]
  by_cases h : w (v j) = i <;> simp [h]

/-- The identity permutation with unit column weights is the identity matrix. -/
theorem monomialMatrix_one :
    monomialMatrix (Equiv.refl (Fin n)) (fun _ => (1 : Rˣ)) = 1 := by
  ext i j
  simp [monomialMatrix, Matrix.one_apply, eq_comm]

/-- Identity-permutation monomial matrices are their diagonal weight matrices. -/
@[simp] theorem monomialMatrix_refl (d : Fin n → Rˣ) :
    monomialMatrix (Equiv.refl (Fin n)) d = Matrix.diagonal (fun j => (d j : R)) := by
  ext i j
  by_cases h : i = j <;> simp [monomialMatrix, Matrix.diagonal, h, eq_comm]

/-- Removing the column weights gives the ordinary permutation frame. -/
theorem monomialMatrix_eq_perm_diagonal (w : Equiv.Perm (Fin n)) (d : Fin n → Rˣ) :
    monomialMatrix w d =
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) *
        Matrix.diagonal (fun j => (d j : R)) := by
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  change (if w j = i then (d j : R) else 0) =
    Matrix.diagonal (fun k => (d k : R)) (w.symm i) j
  by_cases h : w j = i
  · have hs : w.symm i = j := by rw [← h, w.symm_apply_apply]
    simp [h, hs]
  · have hs : w.symm i ≠ j := fun hj => h (by rw [← hj, w.apply_symm_apply])
    simp [h, Matrix.diagonal_apply_ne _ hs]

/-- Conjugating an elementary transvection transports its root and its unit weight ratio. -/
theorem monomialMatrix_transvection (w : Equiv.Perm (Fin n)) (d : Fin n → Rˣ)
    (i j : Fin n) (t : R) :
    monomialMatrix w d * Matrix.transvection i j t =
      Matrix.transvection (w i) (w j) (((d i * (d j)⁻¹ : Rˣ) : R) * t) *
        monomialMatrix w d := by
  ext p q
  by_cases hp : p = w i
  · subst p
    by_cases hq : q = j
    · subst q
      rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same]
      simp only [monomialMatrix, ite_true, Units.val_mul]
      congr 1
      have hcancel : (((d j)⁻¹ : Rˣ) : R) * (d j : R) = 1 := (d j).inv_val
      calc
        t * (d i : R) = (d i : R) * (1 : R) * t := by ring
        _ = (d i : R) * ((((d j)⁻¹ : Rˣ) : R) * (d j : R)) * t := by rw [hcancel]
        _ = (((d i * (d j)⁻¹ : Rˣ) : R) * t) * (d j : R) := by
          simp only [Units.val_mul]
          ring
    · have hne : w q ≠ w j := fun h => hq (w.injective h)
      rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hq,
        Matrix.transvection_mul_apply_same]
      simp [monomialMatrix, hne]
  · by_cases hq : q = j
    · subst q
      rw [Matrix.mul_transvection_apply_same,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hp]
      simp [monomialMatrix, Ne.symm hp]
    · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hq,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hp]

end SchubertIntersections
