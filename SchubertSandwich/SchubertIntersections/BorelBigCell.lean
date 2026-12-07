import SchubertSandwich.FlagVarieties.Schubert.BorelUnits
import SchubertSandwich.SchubertIntersections.CellCoordinates
import SchubertSandwich.SchubertIntersections.ForMathlib.TriangularDeterminant

/-!
# The Borel orbit lies in its pivot big cell

For an invertible upper triangular matrix `b`, the initial columns of `b P_w`
are complementary to the coordinate tail of `w`. Reordering rows turns the
pivot block into a triangular matrix with injectively relabeled indices.

## Main results

* `truncateColumns_perm_upper_det` computes the needed pivot determinant.
* `inBigCell_matrixFlag_upper_perm` places the upper-triangular orbit in its big cell.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

universe u

/-- Conjugating an upper factor past a permutation permutes both of its matrix indices. -/
theorem upper_perm_eq_perm_conjugate {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (b : Matrix (Fin n) (Fin n) R) :
    b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) =
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) * b.submatrix w w := by
  ext r c
  simp only [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, id_eq, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The pivot determinant is the product of the selected upper-triangular diagonal entries. -/
theorem truncateColumns_perm_upper_det {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (j : ℕ) (b : Matrix (Fin n) (Fin n) R)
    (hb : b.IsUpperTriangular) :
    (truncateColumns j (b.submatrix w w)).det =
      ∏ i : Fin n, if i.val < j then b (w i) (w i) else 1 := by
  let k : Fin n → ℕ := fun i => if i.val < j then n + (w i).val else i.val
  have hk : Function.Injective k := by
    intro r c heq
    by_cases hr : r.val < j <;> by_cases hc : c.val < j
    · simp only [k, hr, hc, ite_true] at heq
      exact w.injective (Fin.ext (Nat.add_left_cancel heq))
    · simp only [k, hr, hc, ite_true, ite_false] at heq
      have := c.isLt
      omega
    · simp only [k, hr, hc, ite_true, ite_false] at heq
      have := r.isLt
      omega
    · simp only [k, hr, hc, ite_false] at heq
      exact Fin.ext heq
  have htri : (truncateColumns j (b.submatrix w w)).BlockTriangular k := by
    intro r c hlt
    by_cases hc : c.val < j
    · by_cases hr : r.val < j
      · simp only [k, hc, hr, ite_true] at hlt
        simp only [truncateColumns, Matrix.of_apply, hc, ite_true, Matrix.submatrix_apply]
        exact hb (Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left hlt))
      · simp only [k, hc, hr, ite_true, ite_false] at hlt
        have := r.isLt
        omega
    · have hne : r ≠ c := fun heq => by
        subst c
        exact (lt_irrefl _ hlt)
      simp only [truncateColumns, Matrix.of_apply, hc, ite_false, Matrix.one_apply_ne hne]
  rw [htri.det_eq_prod_diag_of_injective hk]
  apply Finset.prod_congr rfl
  intro i _
  simp only [truncateColumns, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply_eq]

/-- Every pivot block of an upper-triangular orbit representative is invertible. -/
theorem isUnit_det_bigCellBlock_upper_perm {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (j : ℕ) {b : Matrix (Fin n) (Fin n) R}
    (hb : b.IsUpperTriangular) (hdet : IsUnit b.det) :
    IsUnit (bigCellBlock w j
      (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R))).det := by
  rw [upper_perm_eq_perm_conjugate, bigCellBlock_perm_mul, Matrix.det_mul]
  apply IsUnit.mul
  · rw [Matrix.det_permutation]
    exact (Equiv.Perm.sign w.symm).isUnit.map (Int.castRingHom R)
  · rw [truncateColumns_perm_upper_det w j b hb]
    apply IsUnit.prod_univ_iff.mpr
    intro i
    split_ifs
    · exact isUnit_diag_upper hb hdet _
    · exact isUnit_one

/-- The upper-triangular orbit of a permutation flag lies in that permutation's pivot big cell. -/
theorem inBigCell_matrixFlag_upper_perm {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {b : Matrix (Fin n) (Fin n) R}
    (hb : b.IsUpperTriangular) (hdet : IsUnit b.det)
    {hgb : IsUnit (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)).det} :
    InBigCell w (matrixFlag (b *
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)) hgb) :=
  (inBigCell_matrixFlag_iff w _ _).mpr fun j =>
    isUnit_det_bigCellBlock_upper_perm w j.val hb hdet

end SchubertIntersections
