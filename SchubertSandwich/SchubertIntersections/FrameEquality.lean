import SchubertSandwich.SchubertIntersections.FrameFlags
import SchubertSandwich.SchubertIntersections.DiagonalUnitary

/-!
# Equality of flags represented by unitary frames

Two unitary frames represent the same complete flag precisely when their ratio
is diagonal. The intervening diagonal unitary is unique.

## Main results

* `unitaryFlag_eq_iff` characterizes equality by a diagonal frame ratio.
* `existsUnique_diagonal_frame` gives the unique diagonal unitary between equal flags.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry

/-- Two unitary frames give the same flag exactly when their ratio is diagonal. -/
theorem unitaryFlag_eq_iff {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryFlag U = unitaryFlag V ↔ U⁻¹ * V ∈ diagonalUnitarySubgroup (Fin n) ℂ := by
  let : Invertible (U : Matrix (Fin n) (Fin n) ℂ) :=
    (Unitary.isUnit_coe (U := U)).invertible
  let : Invertible (V : Matrix (Fin n) (Fin n) ℂ) :=
    (Unitary.isUnit_coe (U := V)).invertible
  have hnatural : unitaryFlag U = unitaryFlag V ↔
      ∀ m, (FlagVarieties.stdSpan ℂ n m).map
          (Matrix.toLin' (U : Matrix (Fin n) (Fin n) ℂ)) =
        (FlagVarieties.stdSpan ℂ n m).map
          (Matrix.toLin' (V : Matrix (Fin n) (Fin n) ℂ)) := by
    constructor
    · intro h m
      rw [← unitaryFlag_stepNat, ← unitaryFlag_stepNat, h]
    · intro h
      apply CompleteFlag.ext
      intro j
      have heq := h j.val
      rw [← unitaryFlag_stepNat, ← unitaryFlag_stepNat] at heq
      simpa only [CompleteFlag.stepNat_fin] using heq
  rw [hnatural, FlagVarieties.map_stdSpan_eq_map_iff,
    mem_diagonalUnitarySubgroup, unitary_isDiag_iff, Matrix.invOf_eq_nonsing_inv,
    Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem U.prop)]
  rfl

/-- A unique diagonal unitary changes one unitary frame of a flag into another. -/
theorem existsUnique_diagonal_frame {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ)
    (hflag : unitaryFlag U = unitaryFlag V) :
    ∃! D : diagonalUnitarySubgroup (Fin n) ℂ, U * (D : Matrix.unitaryGroup (Fin n) ℂ) = V := by
  let D : diagonalUnitarySubgroup (Fin n) ℂ := ⟨U⁻¹ * V, (unitaryFlag_eq_iff U V).mp hflag⟩
  have hD : U * (D : Matrix.unitaryGroup (Fin n) ℂ) = V := by
    simp only [D, mul_inv_cancel_left]
  refine ⟨D, hD, fun D' hD' => ?_⟩
  apply Subtype.ext
  exact mul_left_cancel (hD'.trans hD.symm)

end SchubertIntersections
