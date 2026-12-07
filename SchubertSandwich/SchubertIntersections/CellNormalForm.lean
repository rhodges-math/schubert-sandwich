import SchubertSandwich.SchubertIntersections.NormalizedEchelon

/-!
# Affine normal form of an upper-triangular flag orbit

The existing pivot-chart adapted matrix normalizes a flag in the Borel orbit.
Triangular elimination proves that the remaining entries are exactly the
inversion coordinates, giving surjectivity of the affine cell parametrization.

## Main results

* `exists_cellFlag_eq_matrixFlag_upper_perm` supplies coordinates for every orbit flag.
* `cellFlag_eq_upper_perm` realizes each affine cell flag in that orbit.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

universe u

/-- Every upper-triangular translate of a permutation flag has unique inversion coordinates. -/
theorem exists_cellFlag_eq_matrixFlag_upper_perm {K : Type u} [CommRing K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {b : Matrix (Fin n) (Fin n) K}
    (hb : b.IsUpperTriangular) (hbdet : IsUnit b.det)
    {hgb : IsUnit (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)).det} :
    ∃! x : CellIndex w → K, cellFlag w x =
      matrixFlag (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)) hgb := by
  let P := matrixFlag (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)) hgb
  have hP : InBigCell w P := inBigCell_matrixFlag_upper_perm w hb hbdet
  let M := bigCellMatrix hP
  let C := (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K))⁻¹ * M
  have hC : C.IsUpperTriangular :=
    (matrixFlag_eq_iff _ M hgb (isUnit_det_bigCellMatrix hP)).mp
      (matrixFlag_bigCellMatrix hP).symm
  have hfactor : M = b *
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) * C := by
    simp only [C, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hgb, Matrix.one_mul]
  have hdiag : ∀ c, M (w c) c = 1 := by
    intro c
    exact adaptedVector_apply_self w (flagSteps P) (isCompl_flagSteps hP) c
  have hprev : ∀ r c, r < c → M (w r) c = 0 := by
    intro r c hrc
    exact adaptedVector_apply_of_lt w (flagSteps P) (isCompl_flagSteps hP) hrc
  have hnormal := eq_cellMatrix_of_normalized w M hdiag hprev
    (upper_orbit_normalized_zero w b C M hb hbdet hC hfactor hprev)
  have hcell : cellFlag w (fun p => M (w p.val.2) p.val.1) = P :=
    (matrixFlag_congr' hnormal.symm).trans (matrixFlag_bigCellMatrix hP)
  refine ⟨fun p => M (w p.val.2) p.val.1, hcell, ?_⟩
  intro y hy
  apply cellFlag_injective w
  exact hy.trans hcell.symm

/-- Each inversion-coordinate flag is an upper-triangular translate of the permutation flag. -/
theorem cellFlag_eq_upper_perm {R : Type u} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) :
    ∃ (b : Matrix (Fin n) (Fin n) R) (_hbdet : IsUnit b.det),
      b.IsUpperTriangular ∧
        ∃ hgb : IsUnit (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)).det,
          cellFlag w x = matrixFlag
            (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)) hgb := by
  have hdet : (cellUpper w x).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (cellUpper_isUpperTriangular w x)]
    exact Finset.prod_eq_one fun i _ => cellUpper_diag w x i
  refine ⟨cellUpper w x, hdet ▸ isUnit_one, cellUpper_isUpperTriangular w x, ?_⟩
  have hgb : IsUnit (cellUpper w x *
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)).det := by
    rw [← cellMatrix_eq_upper_perm]
    exact cellMatrix_isUnit_det w x
  refine ⟨hgb, ?_⟩
  exact matrixFlag_congr' (cellMatrix_eq_upper_perm w x)

end SchubertIntersections
