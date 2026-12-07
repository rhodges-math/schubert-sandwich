import SchubertSandwich.SchubertIntersections.FrameEquality

/-! # Unitary representatives of complete flags

Initial coordinate spans determine the represented flag. Each flag admits a unitary
frame, and two frames of the same flag differ by a unique diagonal unitary.
-/

namespace CompactIncidence

open Schubert.Geometry SchubertIntersections

/-- The initial spans of unitary representatives, their existence, and their diagonal ratios. -/
theorem unitaryFrames_spec :
    ∀ n,
      (∀ (U : Matrix.unitaryGroup (Fin n) ℂ) j,
        (unitaryFlag U).stepNat j =
          (FlagVarieties.stdSpan ℂ n j).map (Matrix.toLin' (U : Matrix (Fin n) (Fin n) ℂ))) ∧
      (∀ F : CompleteFlag ℂ n, ∃ U, unitaryFlag U = F) ∧
      ∀ U V : Matrix.unitaryGroup (Fin n) ℂ,
        unitaryFlag U = unitaryFlag V ↔
          ∃ D : diagonalUnitarySubgroup (Fin n) ℂ, U * (D : Matrix.unitaryGroup (Fin n) ℂ) = V := by
  intro n
  refine ⟨unitaryFlag_stepNat, unitaryFlag_surjective n, ?_⟩
  intro U V
  constructor
  · intro hflag
    exact (existsUnique_diagonal_frame U V hflag).exists
  · rintro ⟨D, hD⟩
    apply (unitaryFlag_eq_iff U V).mpr
    rw [← hD, inv_mul_cancel_left]
    exact D.property

end CompactIncidence
