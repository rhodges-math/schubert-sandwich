import SchubertSandwich.SchubertIntersections.CellFrames
import SchubertSandwich.SchubertIntersections.FlagAction
import Mathlib.Data.Fin.Rev

/-! # Permutation transports of ordinary cell frames -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert.FinPermutation

/-- The canonical permutation matrix as a member of the general linear group. -/
def permMatrixUnit {R : Type*} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  Matrix.GeneralLinearGroup.mk'' (permMatrix n w) (isUnit_det_permMatrix n w)

/-- Left multiplication by the permutation frame permutes rows by the inverse permutation. -/
theorem permMatrix_mul_apply {R : Type*} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (permMatrix (A := R) n w * M) i j = M (w.symm i) j := by
  rw [permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  rfl

/-- Permutation row transport respects composition of permutations. -/
theorem permMatrix_mul_permMatrix {R : Type*} [CommRing R] {n : ℕ}
    (u v : Equiv.Perm (Fin n)) :
    permMatrix (A := R) n v * permMatrix n u = permMatrix n (u.trans v) := by
  ext i j
  rw [permMatrix_mul_apply, permMatrix_apply, permMatrix_apply]
  exact if_congr (v.symm_apply_eq) rfl rfl

/-- The matrix action on a vector applies the inverse permutation to its coordinates. -/
theorem permMatrix_toLin_apply {R : Type*} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : Fin n → R) (i : Fin n) :
    Matrix.toLin' (permMatrix n w) x i = x (w.symm i) := by
  rw [Matrix.toLin'_apply, permMatrix, PEquiv.toMatrix_toPEquiv_mulVec]
  rfl

/-- The permutation matrix for the reversal acts as an involution. -/
theorem revPermMatrixUnit_mul_self {R : Type*} [CommRing R] (n : ℕ) :
    (permMatrixUnit (R := R) (Fin.revPerm : Equiv.Perm (Fin n))) *
      permMatrixUnit Fin.revPerm = 1 := by
  apply Units.ext
  change permMatrix n Fin.revPerm * permMatrix n Fin.revPerm = (1 : Matrix (Fin n) (Fin n) R)
  rw [permMatrix_mul_permMatrix]
  ext i j
  simp only [permMatrix_apply, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev,
    Matrix.one_apply]

/-- Upper-triangular transport of an affine cell flag stays in the same affine cell. -/
theorem exists_cellFlag_eq_flagTransport_upper {n : ℕ}
    (u : Equiv.Perm (Fin n)) (g : UpperUnits n ℂ) (x : CellIndex u → ℂ) :
    ∃ y : CellIndex u → ℂ, cellFlag u y = flagTransport n (g.val, cellFlag u x) := by
  obtain ⟨b, hbdet, hb, hframe, hflag⟩ := cellFlag_eq_upper_perm u x
  let b' := g.val.val * b
  have hdet : IsUnit b'.det := by
    rw [show b' = g.val.val * b from rfl, Matrix.det_mul]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp g.val.isUnit).mul hbdet
  have hupper : b'.IsUpperTriangular := g.property.mul hb
  have hperm : IsUnit (b' * permMatrix n u).det := by
    rw [Matrix.det_mul]
    exact hdet.mul (isUnit_det_permMatrix n u)
  have heq : flagTransport n (g.val, cellFlag u x) =
      matrixFlag (b' * permMatrix n u) hperm := by
    rw [hflag]
    let frame := Matrix.GeneralLinearGroup.mk'' (b * permMatrix n u) hframe
    change flagTransport n (g.val, matrixFlag frame.val
      ((Matrix.isUnit_iff_isUnit_det _).mp frame.isUnit)) = _
    change ((matrixFlag frame.val ((Matrix.isUnit_iff_isUnit_det _).mp frame.isUnit)).transport
      (g.val.val.toLinearEquiv' g.val.isUnit.invertible)) = _
    rw [matrixFlag_units_transport]
    exact matrixFlag_congr' (Matrix.mul_assoc _ _ _).symm
  obtain ⟨y, hy, _⟩ := exists_cellFlag_eq_matrixFlag_upper_perm u hupper hdet (hgb := hperm)
  exact ⟨y, hy.trans heq.symm⟩

/-- A longest-cell pivot chart contains only flags in the longest affine Schubert cell. -/
theorem exists_cellFlag_revPerm_of_inBigCell {R : Type*} [CommRing R] {n : ℕ}
    {P : CoordinateFlag R n} (hP : InBigCell Fin.revPerm P) :
    ∃ x : CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) → R, cellFlag Fin.revPerm x = P := by
  obtain ⟨L, hL, hmatrix⟩ := bigCellMatrix_eq_perm_mul hP
  let x : CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) → R := fun p => L p.1.2 p.1.1
  have hlow : cellLower Fin.revPerm x = L := by
    ext r c
    rcases lt_trichotomy r c with hlt | heq | hgt
    · rw [(cellLower_isLowerUnitriangular Fin.revPerm x).1 (OrderDual.toDual_lt_toDual.mpr hlt),
        hL.1 (OrderDual.toDual_lt_toDual.mpr hlt)]
    · subst r
      rw [cellLower_diag, hL.2]
    · have hinv : (c, r) ∈ inversionSet (Fin.revPerm : Equiv.Perm (Fin n)) :=
        (mem_inversionSet_iff _ _ _).mpr ⟨hgt, Fin.rev_lt_rev.mpr hgt⟩
      exact cellLower_coordinate Fin.revPerm x ⟨(c, r), hinv⟩
  refine ⟨x, ?_⟩
  rw [← matrixFlag_bigCellMatrix hP]
  exact matrixFlag_congr' (by rw [cellMatrix, hlow, hmatrix])

end SchubertIntersections
