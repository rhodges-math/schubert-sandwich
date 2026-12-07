import SchubertSandwich.SchubertIntersections.OppositeCellMeet
import SchubertSandwich.SchubertIntersections.OppositeFrames
import Mathlib.Tactic.Group

/-! # Meeting of equal-degree cells in the open double coset -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation

/-- Two equal-degree affine cells meet at most once when their translating frame
has upper-reversal-upper form. -/
theorem upper_rev_upper_cell_meet {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hdegree : length u = length w) (a b : UpperUnits n ℂ)
    (x : CellIndex (u.trans Fin.revPerm) → ℂ) (y : CellIndex w → ℂ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hf : g = a.val * permMatrixUnit Fin.revPerm * b.val)
    (h : flagTransport n (g⁻¹, cellFlag (u.trans Fin.revPerm) x) = cellFlag w y) :
    u = w ∧ cellFlag (u.trans Fin.revPerm) x =
      flagTransport n (a.val, cellFlag (u.trans Fin.revPerm) (fun _ => (0 : ℂ))) := by
  let J := permMatrixUnit (R := ℂ) (Fin.revPerm : Equiv.Perm (Fin n))
  let P := cellFlag (u.trans Fin.revPerm) x
  obtain ⟨xr, hxr⟩ := exists_cellFlag_eq_flagTransport_upper (u.trans Fin.revPerm) a.inverse x
  obtain ⟨yr, hyr⟩ := exists_cellFlag_eq_flagTransport_upper w b y
  have heq : cellFlag (u.trans Fin.revPerm) xr = flagTransport n (J, cellFlag w yr) := by
    rw [hxr, hyr, ← h, ← flagTransport_mul b.val g⁻¹,
      ← flagTransport_mul J (b.val * g⁻¹)]
    change flagTransport n (a.val⁻¹, P) = flagTransport n (J * (b.val * g⁻¹), P)
    have hg : J * (b.val * g⁻¹) = a.val⁻¹ := by
      change g = a.val * J * b.val at hf
      rw [hf]
      group
    rw [hg]
  obtain ⟨hu, hc⟩ := oppositeCell_meet_equal_length hdegree xr yr heq
  refine ⟨hu, ?_⟩
  have hp := congrArg (fun Q : CoordinateFlag ℂ n => flagTransport n (a.val, Q)) hc
  rw [hxr] at hp
  change flagTransport n (a.val, flagTransport n (a.val⁻¹, P)) = _ at hp
  rw [flagTransport_mul_inv] at hp
  exact hp

/-- The coordinate flag followed by the left upper factor lies in both translated open
cells when the two indices agree. -/
theorem upper_rev_upper_coordinate_meet {n : ℕ} (u : Equiv.Perm (Fin n))
    (a b : UpperUnits n ℂ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hf : g = a.val * permMatrixUnit Fin.revPerm * b.val) :
    let P := flagTransport n (a.val, cellFlag (u.trans Fin.revPerm) (fun _ => (0 : ℂ)))
    P ∈ Set.range (cellFlag (R := ℂ) (u.trans Fin.revPerm)) ∧
      flagTransport n (g⁻¹, P) ∈ Set.range (cellFlag (R := ℂ) u) := by
  let J := permMatrixUnit (R := ℂ) (Fin.revPerm : Equiv.Perm (Fin n))
  let P := flagTransport n (a.val, cellFlag (u.trans Fin.revPerm) (fun _ => (0 : ℂ)))
  let Q := flagTransport n (b.val⁻¹, cellFlag u (fun _ => (0 : ℂ)))
  have hQ : flagTransport n (g, Q) = P := by
    change flagTransport n (g, flagTransport n (b.val⁻¹, cellFlag u (fun _ => (0 : ℂ)))) = _
    rw [← flagTransport_mul, hf, mul_inv_cancel_right, flagTransport_mul,
      flagTransport_perm_cellFlag_zero]
  have hinv : flagTransport n (g⁻¹, P) = Q := by
    rw [← hQ, flagTransport_inv_mul]
  change P ∈ _ ∧ flagTransport n (g⁻¹, P) ∈ _
  rw [hinv]
  exact ⟨exists_cellFlag_eq_flagTransport_upper (u.trans Fin.revPerm) a _,
    exists_cellFlag_eq_flagTransport_upper u b.inverse _⟩

end SchubertIntersections
