import SchubertSandwich.SchubertIntersections.OppositeCellTransport

/-! # Factorization of a frame in the opposite pivot open -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- The inverse of an upper-triangular invertible matrix is again upper triangular. -/
def UpperUnits.inverse {n : ℕ} (g : UpperUnits n ℂ) : UpperUnits n ℂ := by
  let M : Matrix (Fin n) (Fin n) ℂ := g.val.val
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp g.val.isUnit
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  have hI : IsUnit I.det := by simp only [I, Matrix.det_one, isUnit_one]
  have hflag : matrixFlag M hM = matrixFlag I hI := by
    have hprod : IsUnit (I * M).det := by rw [Matrix.det_mul]; exact hI.mul hM
    have hf := matrixFlag_mul_of_upper I M hI hprod hM g.property
    simpa only [I, Matrix.one_mul] using hf
  have hupper := (matrixFlag_eq_iff M I hM hI).mp hflag
  refine ⟨g.val⁻¹, ?_⟩
  simpa only [I, Matrix.mul_one, Matrix.GeneralLinearGroup.coe_inv] using hupper

/-- An invertible frame with its flag in the reversal pivot open admits the two upper factors
of the open double coset. -/
theorem exists_upper_rev_upper {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hg : InBigCell Fin.revPerm (matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit))) :
    ∃ a b : UpperUnits n ℂ, g = a.val * (permMatrixUnit Fin.revPerm) * b.val := by
  obtain ⟨x, hx⟩ := exists_cellFlag_revPerm_of_inBigCell hg
  let J := permMatrixUnit (R := ℂ) (Fin.revPerm : Equiv.Perm (Fin n))
  let frame := cellFrame (R := ℂ) (Fin.revPerm : Equiv.Perm (Fin n)) x
  let a := frame * J
  let b := frame⁻¹ * g
  have hJ : J * J = 1 := revPermMatrixUnit_mul_self n
  have hJMatrix : J.val * J.val = 1 := congrArg Units.val hJ
  have haMatrix : a.val = cellUpper Fin.revPerm x := by
    change cellMatrix Fin.revPerm x * J.val = _
    rw [cellMatrix_eq_upper_perm, Matrix.mul_assoc]
    change cellUpper Fin.revPerm x * (J.val * J.val) = _
    rw [hJMatrix, Matrix.mul_one]
  have ha : a.val.IsUpperTriangular := by
    rw [haMatrix]
    exact cellUpper_isUpperTriangular Fin.revPerm x
  have hb : b.val.IsUpperTriangular := by
    have hh : matrixFlag frame.val ((Matrix.isUnit_iff_isUnit_det _).mp frame.isUnit) =
        matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) := hx
    have hu := (matrixFlag_eq_iff frame.val g.val _ _).mp hh
    simpa only [b, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv] using hu
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  change g = (frame * J) * J * (frame⁻¹ * g)
  rw [mul_assoc frame J J, hJ, mul_one, mul_inv_cancel_left]

end SchubertIntersections
