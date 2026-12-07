import SchubertSandwich.SchubertIntersections.PluckerBoundaryChart

/-! # Inverse coordinates for the transverse chart

On the overlap of the two pivot charts, normalize in the starting chart and read
the original inversion entries and the transverse entry. This is a smooth left
inverse of the transverse parametrization at every nonzero parameter.
-/

namespace SchubertIntersections

open FlagVarieties Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

/-- Read the boundary parameters from a flag given in the exchanged cell's coordinates. -/
def pluckerBoundaryInverse {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (a : CellIndex (y * Equiv.swap p q) → ℂ) : (CellIndex y → ℂ) × ℂ :=
  pluckerBoundaryCoordinates y p q
    (fun r c => pivotNormalizedMatrix y (cellMatrix (y * Equiv.swap p q) a) (y r) c)

attribute [local irreducible] cellFlag pluckerBoundaryFlag pivotNormalizedMatrix cellMatrix

/-- The overlap's normalized inverse recovers all parameters of the transverse family. -/
theorem pluckerBoundaryInverse_leftInverse {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) (hy : y p < y q)
    (z : (CellIndex y → ℂ) × ℂ) (ht : z.2 ≠ 0) :
    pluckerBoundaryInverse y p q (pluckerBoundaryCellCoordinates y p q z) = z := by
  let a := pluckerBoundaryCellCoordinates y p q z
  have hf := cellFlag_pluckerBoundaryCellCoordinates y p q hpq hy z ht
  have hQ := pluckerBoundaryFlag_inBigCell y p q hpq z.1 z.2
  have hP : InBigCell y (cellFlag (y * Equiv.swap p q) a) := hf.symm ▸ hQ
  unfold cellFlag at hP hf
  unfold pluckerBoundaryFlag at hQ hf
  have hn := pivotNormalizedMatrix_eq_of_flag_eq y
    (cellMatrix (y * Equiv.swap p q) a) (pluckerBoundaryFrame y p q z.1 z.2)
    (cellMatrix_isUnit_det (y * Equiv.swap p q) a)
    (pluckerBoundaryFrame_isUnit_det y p q hpq z.1 z.2) hP hQ hf
  have hframe : pivotNormalizedMatrix y (pluckerBoundaryFrame y p q z.1 z.2) =
      pluckerBoundaryFrame y p q z.1 z.2 := by
    have hbig := pluckerBoundaryFlag_bigCellMatrix y p q hpq z.1 z.2
    unfold pluckerBoundaryFlag at hbig
    exact (pivotNormalizedMatrix_eq_bigCellMatrix y _
      (pluckerBoundaryFrame_isUnit_det y p q hpq z.1 z.2) hQ).trans
        hbig
  have hlower : (fun r c => pivotNormalizedMatrix y (cellMatrix (y * Equiv.swap p q) a)
      (y r) c) = pluckerBoundaryLower y p q z.1 z.2 := by
    rw [hn, hframe]
    ext r c
    simp only [pluckerBoundaryFrame_eq_perm, permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq]
  change pluckerBoundaryCoordinates y p q _ = z
  rw [hlower]
  exact pluckerBoundaryCoordinates_leftInverse y p q hy z

private theorem cellMatrix_entry_contDiff {n : ℕ} (w : Equiv.Perm (Fin n))
    (r c : Fin n) (k : WithTop ℕ∞) :
    ContDiff ℂ k (fun a : CellIndex w → ℂ => cellMatrix w a r c) := by
  unfold cellMatrix
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro j _
  have hentry : ContDiff ℂ k (fun M : Matrix (Fin n) (Fin n) ℂ => M j c) :=
    ((Matrix.entryLinearMap (R := ℂ) ℂ j c :
      Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap).contDiff
  exact contDiff_const.mul (hentry.comp (contDiff_cellLower w k))

/-- The inverse parameters vary smoothly wherever the starting pivot chart is defined. -/
theorem contDiffAt_pluckerBoundaryInverse {n : ℕ} (y : Equiv.Perm (Fin n))
    (p q : Fin n) (k : WithTop ℕ∞) (a : CellIndex (y * Equiv.swap p q) → ℂ)
    (hP : InBigCell y (cellFlag (y * Equiv.swap p q) a)) :
    ContDiffAt ℂ k (pluckerBoundaryInverse y p q) a := by
  unfold cellFlag at hP
  have hB := (inBigCell_matrixFlag_iff y (cellMatrix (y * Equiv.swap p q) a)
    (cellMatrix_isUnit_det (y * Equiv.swap p q) a)).mp hP
  have hn (r c : Fin n) : ContDiffAt ℂ k
      (fun b => pivotNormalizedMatrix y (cellMatrix (y * Equiv.swap p q) b) (y r) c) a := by
    apply contDiffAt_pivotNormalizedMatrix_entry
    · intro i j
      exact (cellMatrix_entry_contDiff (y * Equiv.swap p q) i j k).contDiffAt
    · intro c
      exact hB ⟨c.val + 1, by omega⟩
  unfold pluckerBoundaryInverse pluckerBoundaryCoordinates
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℂ k (fun b => ∑ j : Fin n,
      pivotNormalizedMatrix y (cellMatrix (y * Equiv.swap p q) b) (y i.val.2) j *
        Matrix.transvection q p
          (-pivotNormalizedMatrix y (cellMatrix (y * Equiv.swap p q) b) (y q) p)
            j i.val.1) a
    apply ContDiffAt.sum
    intro j _
    have ht : ContDiffAt ℂ k (fun b => Matrix.transvection q p
        (-pivotNormalizedMatrix y (cellMatrix (y * Equiv.swap p q) b) (y q) p)
          j i.val.1) a := by
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      split_ifs <;> first | exact contDiffAt_const.add (hn q p).neg | fun_prop
    exact (hn i.val.2 j).mul ht
  · exact hn q p

end

end SchubertIntersections
