import SchubertSandwich.SchubertIntersections.PluckerCoordinates

/-! # The nonzero elementary curve has the swapped Bruhat position

The elementary lower entry is factored into an upper transvection, the swapped
permutation matrix, and an invertible upper matrix. Both changes of frame are explicit.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

noncomputable section

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The diagonal change of basis in the two selected columns of the elementary curve. -/
def pluckerRootDiagonal (p q : Fin n) (t : K) (i : Fin n) : K :=
  if i = p then t else if i = q then -(Ring.inverse t) else 1

/-- The right upper factor of the nonzero elementary curve. -/
def pluckerRootRight (p q : Fin n) (t : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (pluckerRootDiagonal p q t) * Matrix.transvection p q (Ring.inverse t)

/-- All diagonal factors are units when the parameter is a unit. -/
theorem pluckerRootDiagonal_isUnit (p q : Fin n) {t : K} (ht : IsUnit t) (i : Fin n) :
    IsUnit (pluckerRootDiagonal p q t i) := by
  unfold pluckerRootDiagonal
  split_ifs
  · exact ht
  · exact ht.ringInverse.neg
  · exact isUnit_one

/-- The right factor is invertible at every unit parameter. -/
theorem pluckerRootRight_isUnit_det (p q : Fin n) (hpq : p ≠ q) {t : K} (ht : IsUnit t) :
    IsUnit (pluckerRootRight p q t).det := by
  simp only [pluckerRootRight, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_transvection_of_ne p q hpq, mul_one]
  exact IsUnit.prod_univ_iff.mpr (fun i => pluckerRootDiagonal_isUnit p q ht i)

/-- An upper-position elementary transvection is upper triangular. -/
theorem pluckerTransvection_isUpperTriangular (p q : Fin n) (hpq : p < q) (t : K) :
    (Matrix.transvection p q t).IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  have hij : i ≠ j := ne_of_gt hji
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, ite_eq_right hij,
    zero_add, Matrix.single_apply]
  by_cases hi : i = p
  · subst i
    have hj : j ≠ q := by intro heq; subst j; omega
    simp [Ne.symm hj]
  · simp [Ne.symm hi]

/-- Ordered column positions make the right factor upper triangular. -/
theorem pluckerRootRight_isUpperTriangular (p q : Fin n) (hpq : p < q) (t : K) :
    (pluckerRootRight p q t).IsUpperTriangular := by
  have hd : (Matrix.diagonal (pluckerRootDiagonal p q t)).IsUpperTriangular := by
    intro i j hji
    exact Matrix.diagonal_apply_ne' _ (ne_of_lt hji)
  exact hd.mul (pluckerTransvection_isUpperTriangular p q hpq (Ring.inverse t))

/-- The nonzero elementary frame factors through the permutation with p and q exchanged. -/
theorem pluckerRootCurve_factor (y : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p ≠ q)
    {t : K} (ht : IsUnit t) :
    pluckerRootCurve y p q t = Matrix.transvection (y p) (y q) (Ring.inverse t) *
      permMatrix n (y * Equiv.swap p q) * pluckerRootRight p q t := by
  rcases ht with ⟨u, rfl⟩
  have hqp : q ≠ p := hpq.symm
  have hInject (a b : Fin n) : y a = y b ↔ a = b := y.injective.eq_iff
  ext i j
  simp only [pluckerRootRight, ← Matrix.mul_assoc]
  by_cases hjq : j = q
  · subst j
    simp only [Matrix.mul_transvection_apply_same, Matrix.mul_diagonal,
      mul_permMatrix_apply, pluckerRootCurve]
    by_cases hip : i = y p <;> by_cases hiq : i = y q <;>
      simp_all [Matrix.transvection, pluckerRootDiagonal, eq_comm]
  · simp only [Matrix.mul_transvection_apply_of_ne _ _ _ _ hjq, Matrix.mul_diagonal,
      mul_permMatrix_apply, pluckerRootCurve]
    by_cases hjp : j = p <;> by_cases hip : i = y p <;> by_cases hiq : i = y q <;>
      simp_all [Matrix.transvection, pluckerRootDiagonal,
        Matrix.one_apply, Equiv.swap_apply_def, eq_comm]

end

end SchubertIntersections
