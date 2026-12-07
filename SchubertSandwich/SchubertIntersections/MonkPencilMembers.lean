import SchubertSandwich.SchubertIntersections.MonkEndpointCounts
import SchubertSandwich.SchubertIntersections.PluckerPencilProper

/-! # The common pencil on a one-dimensional Schubert slice

The two selected sections belong to the second and third Schubert conditions.
Reversing these two conditions and their matrices gives the reciprocal affine
chart of the same pencil.
-/

namespace SchubertIntersections

open FlagVarieties
open Schubert.FinPermutation

/-- The common pencil member on the Schubert slice defining the cut-convolution relation. -/
def monkPencilMember {n : ℕ} (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (t : ℂ) : Set (CoordinateFlag ℂ n) :=
  schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh ∩
    pluckerPencilSet (v.trans Fin.revPerm) w cut (gh.1⁻¹).val (gh.2⁻¹).val t

/-- The cut-convolution degree condition makes the original Schubert slice one-dimensional. -/
theorem monkPencil_dimension {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hdegree : length w = length u + length v + 1) :
    length (u.trans Fin.revPerm) + length (v.trans Fin.revPerm) + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1 := by
  have hu := length_trans_revPerm_add u
  have hv := length_trans_revPerm_add v
  omega

/-- Every member of the common pencil is closed in the compact analytic flag space. -/
theorem isClosed_monkPencilMember {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (t : ℂ) : IsClosed (monkPencilMember cut u v w gh t) := by
  have hS : IsClosed (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh) :=
    (isClosed_threeFlagIncidence (isClosed_schubertSet _) (isClosed_schubertSet _)
      (isClosed_schubertSet _)).preimage (continuous_id.prodMk continuous_const)
  exact hS.inter (isClosed_pluckerPencilSet _ _ cut (gh.1⁻¹).val (gh.2⁻¹).val t)

/-- Reversing the last two Schubert conditions identifies the reciprocal affine pencil chart. -/
theorem monkPencilMember_reverse {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    {t : ℂ} (ht : t ≠ 0) :
    monkPencilMember cut u v w gh t =
      monkPencilMember cut u (w.trans Fin.revPerm) (v.trans Fin.revPerm) (gh.2, gh.1) t⁻¹ := by
  have hrev (a : Equiv.Perm (Fin n)) : (a.trans Fin.revPerm).trans Fin.revPerm = a := by
    ext i
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
  have hS : schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh =
      schubertIntersectionSet (u.trans Fin.revPerm) w (v.trans Fin.revPerm) (gh.2, gh.1) := by
    ext P
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  simp only [monkPencilMember, hrev]
  rw [hS, pluckerPencilSet_reverse _ _ cut _ _ ht]

end SchubertIntersections
