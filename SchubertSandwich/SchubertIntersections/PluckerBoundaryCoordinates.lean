import SchubertSandwich.SchubertIntersections.PluckerCoordinates
import SchubertSandwich.SchubertIntersections.MonkBruhat

/-! # Affine coordinates transverse to a boundary cell

The lower triangular frame of a cell is multiplied by one lower transvection. At an
increasing pivot pair its new entry is exactly t, and multiplication by the inverse
transvection recovers all the original cell coordinates.
-/

namespace SchubertIntersections

open FlagVarieties Matrix Schubert Schubert.FinPermutation

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Add the selected transverse lower entry to the normalized affine cell frame. -/
def pluckerBoundaryLower (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (x : CellIndex y → R) (t : R) : Matrix (Fin n) (Fin n) R :=
  cellLower y x * Matrix.transvection q p t

/-- An increasing-value pair has no coordinate in the original cell. -/
theorem cellLower_ascent_entry (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hy : y p < y q) (x : CellIndex y → R) : cellLower y x q p = 0 := by
  have hqp : q ≠ p := fun heq => (ne_of_lt hy) (congrArg y heq).symm
  have hnot : (p, q) ∉ inversionSet y := by
    simp only [inversionSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ => not_lt.mpr hy.le
  simp only [cellLower, ite_eq_right hqp, dite_eq_right hnot]

/-- The new lower entry recovers the transverse parameter. -/
theorem pluckerBoundaryLower_entry (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hy : y p < y q) (x : CellIndex y → R) (t : R) :
    pluckerBoundaryLower y p q x t q p = t := by
  simp only [pluckerBoundaryLower, Matrix.mul_transvection_apply_same,
    cellLower_ascent_entry y p q hy, cellLower_diag, mul_one, zero_add]

/-- Removing the new transvection recovers the original lower cell matrix. -/
theorem pluckerBoundaryLower_cancel (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p ≠ q) (x : CellIndex y → R) (t : R) :
    pluckerBoundaryLower y p q x t * Matrix.transvection q p (-t) = cellLower y x := by
  simp only [pluckerBoundaryLower, Matrix.mul_assoc,
    Matrix.transvection_mul_transvection_same q p hpq.symm, add_neg_cancel,
    Matrix.transvection_zero, mul_one]

/-- Read the cell and transverse coordinates from an arbitrary matrix in the ambient lower chart. -/
def pluckerBoundaryCoordinates (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (M : Matrix (Fin n) (Fin n) R) : (CellIndex y → R) × R :=
  (fun i => (M * Matrix.transvection q p (-M q p)) i.val.2 i.val.1, M q p)

/-- The transverse coordinate reader commutes with every homomorphism of coefficient rings. -/
theorem map_pluckerBoundaryCoordinates {S : Type*} [CommRing S] (f : R →+* S)
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (M : Matrix (Fin n) (Fin n) R) :
    ((fun i => f ((pluckerBoundaryCoordinates y p q M).1 i)),
      f (pluckerBoundaryCoordinates y p q M).2) =
        pluckerBoundaryCoordinates y p q (M.map f) := by
  have ht : (Matrix.transvection q p (-M q p)).map f =
      Matrix.transvection q p (-f (M q p)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, map_add, apply_ite, map_one, map_zero, map_neg]
    split_ifs <;> rfl
  apply Prod.ext
  · funext i
    change f ((M * Matrix.transvection q p (-M q p)) i.val.2 i.val.1) = _
    change ((M * Matrix.transvection q p (-M q p)).map f) i.val.2 i.val.1 = _
    rw [Matrix.map_mul, ht]
    rfl
  · rfl

/-- The polynomial coordinate reader is a left inverse of the transverse affine parametrization. -/
theorem pluckerBoundaryCoordinates_leftInverse (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hy : y p < y q) :
    Function.LeftInverse (pluckerBoundaryCoordinates y p q)
      (fun z : (CellIndex y → R) × R => pluckerBoundaryLower y p q z.1 z.2) := by
  intro z
  have hpq : p ≠ q := fun heq => (ne_of_lt hy) (congrArg y heq)
  apply Prod.ext
  · funext i
    change (pluckerBoundaryLower y p q z.1 z.2 *
      Matrix.transvection q p (-pluckerBoundaryLower y p q z.1 z.2 q p)) i.val.2 i.val.1 = z.1 i
    rw [pluckerBoundaryLower_entry y p q hy, pluckerBoundaryLower_cancel y p q hpq,
      cellLower_coordinate]
  · exact pluckerBoundaryLower_entry y p q hy z.1 z.2

/-- The transverse affine coordinates are unique over every commutative coefficient ring. -/
theorem pluckerBoundaryLower_injective (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hy : y p < y q) :
    Function.Injective (fun z : (CellIndex y → R) × R => pluckerBoundaryLower y p q z.1 z.2) :=
  (pluckerBoundaryCoordinates_leftInverse y p q hy).injective

/-- A lower-position transvection is lower unitriangular. -/
theorem pluckerLowerTransvection_lower (p q : Fin n) (hpq : p < q) (t : R) :
    IsLowerUnitriangular (Matrix.transvection q p t) := by
  constructor
  · intro i j hij
    change i < j at hij
    have hne : i ≠ j := ne_of_lt hij
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      ite_eq_right hne, zero_add, Matrix.single_apply]
    by_cases hi : i = q
    · subst i
      have hj : p ≠ j := by intro heq; subst j; omega
      simp [hj]
    · simp [Ne.symm hi]
  · intro i
    by_cases hi : i = q
    · subst i
      simp [Matrix.transvection, ne_of_lt hpq]
    · simp [Matrix.transvection, Ne.symm hi]

/-- The transverse cell matrices stay in the same ambient lower-unitriangular chart. -/
theorem pluckerBoundaryLower_unitriangular (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (x : CellIndex y → R) (t : R) :
    IsLowerUnitriangular (pluckerBoundaryLower y p q x t) :=
  (cellLower_isLowerUnitriangular y x).mul (pluckerLowerTransvection_lower p q hpq t)

end SchubertIntersections
