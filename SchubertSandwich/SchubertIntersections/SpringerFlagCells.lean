import SchubertSandwich.FlagVarieties.Schubert.SpringerCells
import SchubertSandwich.SchubertIntersections.CellNormalForm

/-! # Column flags of Bruhat double cells

An invertible upper right factor fixes the represented flag. Upper triangular
left translates of a permutation frame are the normalized Schubert cell.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

variable {K : Type*} [Field K] {n : ℕ}

/-- Every matrix in an upper Bruhat double cell represents a flag in its ordinary cell. -/
theorem borelDoubleCell_flag (w : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M.det) (hcell : M ∈ borelDoubleCell w) :
    matrixFlag M hM ∈ Set.range (cellFlag (R := K) w) := by
  obtain ⟨b, c, hfactor⟩ := (mem_borelDoubleCell_iff w M).mp hcell
  have hb : IsUnit b.val.val.det := (Matrix.isUnit_iff_isUnit_det _).mp b.val.isUnit
  have hc : IsUnit c.val.val.det := (Matrix.isUnit_iff_isUnit_det _).mp c.val.isUnit
  have hP : IsUnit (b.val.val *
      (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)).det := by
    rw [Matrix.det_mul, Matrix.det_permutation]
    exact hb.mul ((Equiv.Perm.sign w.symm).isUnit.map (Int.castRingHom K))
  obtain ⟨x, hx, _⟩ := exists_cellFlag_eq_matrixFlag_upper_perm w b.prop hb (hgb := hP)
  refine ⟨x, ?_⟩
  rw [hx]
  exact ((matrixFlag_congr' hfactor).trans
    (matrixFlag_mul_of_upper _ c.val.val hP (hfactor ▸ hM) hc c.prop)).symm

end SchubertIntersections
