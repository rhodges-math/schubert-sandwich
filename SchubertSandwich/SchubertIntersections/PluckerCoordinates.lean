import SchubertSandwich.SchubertIntersections.CellMinors
import SchubertSandwich.SchubertIntersections.SchubertRankMinors
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Plücker coordinates normalized at a permutation flag

The selected permutation pivots order the rows of a column minor. This normalization
makes the coordinate equal to one on the associated affine cell. A crossing elementary
curve replaces exactly one pivot and has coordinate equal to its parameter.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n r : ℕ}

/-- The column minor whose selected row pivots are ordered by the permutation. -/
def pluckerCoordinate (w : Equiv.Perm (Fin n)) (J : Fin r ↪o Fin n)
    (g : Matrix (Fin n) (Fin n) R) : R :=
  (g.submatrix (fun i => w (J i)) J).det

/-- Plücker coordinates commute with a change of coefficient ring. -/
theorem map_pluckerCoordinate {S : Type*} [CommRing S] (f : R →+* S)
    (w : Equiv.Perm (Fin n)) (J : Fin r ↪o Fin n) (g : Matrix (Fin n) (Fin n) R) :
    f (pluckerCoordinate w J g) = pluckerCoordinate w J (g.map f) := by
  rw [pluckerCoordinate, RingHom.map_det]
  rfl

/-- Every affine cell representative has normalized Plücker coordinate one. -/
theorem pluckerCoordinate_cellMatrix (w : Equiv.Perm (Fin n)) (J : Fin r ↪o Fin n)
    (x : CellIndex w → R) : pluckerCoordinate w J (cellMatrix w x) = 1 := by
  exact cellMatrix_pivot_minor_det w x J

/-- A normalized lower frame has unit Plücker coordinate at each of its selected initial pivots. -/
theorem pluckerCoordinate_perm_lower (w : Equiv.Perm (Fin n)) (J : Fin r ↪o Fin n)
    (L : Matrix (Fin n) (Fin n) R) (hL : IsLowerUnitriangular L) :
    pluckerCoordinate w J (permMatrix n w * L) = 1 := by
  have hm : (permMatrix n w * L).submatrix (fun i => w (J i)) J = L.submatrix J J := by
    ext i j
    simp only [permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, id_eq]
  have ht : (L.submatrix J J).IsLowerTriangular := by
    intro i j hij
    exact hL.1 (J.strictMono hij)
  rw [pluckerCoordinate, hm, Matrix.det_of_isLowerTriangular _ ht]
  simp only [Matrix.submatrix_apply, hL.2, Finset.prod_const_one]

/-- The elementary curve adds the q pivot to column p of the permutation flag. -/
def pluckerRootCurve (y : Equiv.Perm (Fin n)) (p q : Fin n) (t : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.transvection (y q) (y p) t * permMatrix n y

/-- At parameter zero the elementary curve is its initial permutation matrix. -/
@[simp] theorem pluckerRootCurve_zero (y : Equiv.Perm (Fin n)) (p q : Fin n) :
    pluckerRootCurve y p q (0 : R) = permMatrix n y := by
  simp only [pluckerRootCurve, Matrix.transvection_zero, one_mul]

/-- Distinct endpoints make every member of the elementary curve invertible. -/
theorem pluckerRootCurve_isUnit_det (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p ≠ q) (t : R) : IsUnit (pluckerRootCurve y p q t).det := by
  simp only [pluckerRootCurve, Matrix.det_mul,
    Matrix.det_transvection_of_ne (y q) (y p) (y.injective.ne hpq.symm), one_mul]
  exact isUnit_det_permMatrix n y

/-- If the chosen columns contain p and omit q, the new normalized minor is the parameter. -/
theorem pluckerCoordinate_rootCurve_cross (y : Equiv.Perm (Fin n))
    (J : Fin r ↪o Fin n) (p : Fin r) (q : Fin n) (hq : q ∉ Set.range J) (t : R) :
    pluckerCoordinate (y * Equiv.swap (J p) q) J (pluckerRootCurve y (J p) q t) = t := by
  have hqne (i : Fin r) : J i ≠ q := fun heq => hq ⟨i, heq⟩
  have hrow (i : Fin r) : (y * Equiv.swap (J p) q) (J i) =
      if i = p then y q else y (J i) := by
    by_cases hi : i = p
    · subst i
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, ite_true]
    · simp only [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (J.injective.ne hi) (hqne i), ite_eq_right hi]
  have hm : (pluckerRootCurve y (J p) q t).submatrix
      (fun i => (y * Equiv.swap (J p) q) (J i)) J =
      Matrix.diagonal (fun i => if i = p then t else 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, hrow]
    by_cases hi : i = p
    · subst i
      simp only [ite_true, pluckerRootCurve, Matrix.transvection_mul_apply_same,
        permMatrix_apply, y.injective.eq_iff, J.injective.eq_iff, Matrix.diagonal_apply]
      simp [Ne.symm (hqne j)]
    · rw [ite_eq_right hi]
      have hne : y (J i) ≠ y q := y.injective.ne (hqne i)
      simp only [pluckerRootCurve,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hne, permMatrix_apply,
        y.injective.eq_iff, J.injective.eq_iff, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst j
        simp only [ite_true, ite_eq_right hi]
      · simp only [ite_eq_right hij]
  unfold pluckerCoordinate
  rw [hm, Matrix.det_diagonal]
  simp

end SchubertIntersections
