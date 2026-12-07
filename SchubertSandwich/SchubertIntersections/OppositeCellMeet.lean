import SchubertSandwich.SchubertIntersections.OppositeCellRanks

/-! # The meeting of opposite affine cells of complementary equal degree -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation

private theorem flagTransport_perm_cellFrame {n : ℕ} (u v : Equiv.Perm (Fin n))
    (x : CellIndex u → ℂ) :
    flagTransport n (permMatrixUnit v, cellFlag u x) =
      matrixFlag (permMatrix n (u.trans v) * cellLower u x)
        (isUnit_det_perm_mul (u.trans v) (cellLower_isLowerUnitriangular u x)) := by
  let g := permMatrixUnit (R := ℂ) v
  let a := cellFrame u x
  calc
    _ = matrixFlag (g * a).val ((Matrix.isUnit_iff_isUnit_det _).mp (g * a).isUnit) :=
      matrixFlag_units_transport g a
    _ = _ := by
      apply matrixFlag_congr'
      change permMatrix n v * (permMatrix n u * cellLower u x) = _
      rw [← Matrix.mul_assoc, permMatrix_mul_permMatrix]

private theorem cellLower_zero_coordinates {n : ℕ} (u : Equiv.Perm (Fin n)) :
    cellLower u (fun _ => (0 : ℂ)) = 1 := by
  ext i j
  unfold cellLower
  rw [Matrix.one_apply]
  by_cases h : i = j
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    split <;> rfl

/-- Permutation transport of a coordinate flag just permutes its successive coordinate axes. -/
theorem flagTransport_perm_cellFlag_zero {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    flagTransport n (permMatrixUnit v, cellFlag u (fun _ => (0 : ℂ))) =
      cellFlag (u.trans v) (fun _ => (0 : ℂ)) := by
  rw [flagTransport_perm_cellFrame]
  apply matrixFlag_congr'
  change permMatrix n (u.trans v) * cellLower u (fun _ => (0 : ℂ)) =
    permMatrix n (u.trans v) * cellLower (u.trans v) (fun _ => (0 : ℂ))
  rw [cellLower_zero_coordinates, cellLower_zero_coordinates]

private theorem cellFlag_eq_zero_of_opposite {n : ℕ} (u : Equiv.Perm (Fin n))
    (x : CellIndex (u.trans Fin.revPerm) → ℂ) (y : CellIndex u → ℂ)
    (h : cellFlag (u.trans Fin.revPerm) x =
      flagTransport n (permMatrixUnit Fin.revPerm, cellFlag u y)) :
    cellFlag (u.trans Fin.revPerm) x = cellFlag (u.trans Fin.revPerm) (fun _ => (0 : ℂ)) := by
  let v := u.trans Fin.revPerm
  have hlow : cellLower v x = cellLower u y := by
    rw [flagTransport_perm_cellFrame] at h
    exact perm_mul_eq_of_matrixFlag_eq v (cellLower_isLowerUnitriangular v x)
      (cellLower_isLowerUnitriangular u y) h
  have hcoords (p : CellIndex v) : x p = 0 := by
    have hp := (mem_inversionSet_iff v _ _).mp p.property
    have hnot : (p.val.1, p.val.2) ∉ inversionSet u := by
      intro hui
      have hu := ((mem_inversionSet_iff u _ _).mp hui).2
      have hv : (u p.val.2).rev < (u p.val.1).rev := hp.2
      exact (Fin.rev_lt_rev.mp hv).not_gt hu
    rw [← cellLower_coordinate v x p, hlow]
    simp only [cellLower, hp.1.ne', ite_false, dite_eq_right hnot]
  have hx : x = fun _ => (0 : ℂ) := funext hcoords
  rw [hx]

/-- If the two indices have equal length, an opposite-cell intersection is a coordinate flag
and the two indices are equal. -/
theorem oppositeCell_meet_equal_length {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hdegree : length u = length w)
    (x : CellIndex (u.trans Fin.revPerm) → ℂ) (y : CellIndex w → ℂ)
    (h : cellFlag (u.trans Fin.revPerm) x =
      flagTransport n (permMatrixUnit Fin.revPerm, cellFlag w y)) :
    u = w ∧ cellFlag (u.trans Fin.revPerm) x =
      cellFlag (u.trans Fin.revPerm) (fun _ => (0 : ℂ)) := by
  have heq := eq_of_strongBruhatLE_of_length_eq (bruhatLE_of_opposite_cell_flags x y h) hdegree
  refine ⟨heq, ?_⟩
  subst w
  exact cellFlag_eq_zero_of_opposite u x y h

end SchubertIntersections
