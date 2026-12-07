import SchubertSandwich.FlagVarieties.Charts.FieldCover
import SchubertSandwich.FlagVarieties.Foundations.Flags.Field
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Lean.Elab.Tactic.Omega

/-!
# Adapted bases for complete flags

Coordinate elimination produces a basis whose initial spans are the given flag.
The basis is constructed from the adapted vectors of a suitable pivot chart.

## Main results

* `exists_basis_flag` gives an adapted basis for every complete flag over a field.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry
open scoped Matrix

universe u

/-- Every complete flag over a field is the chain of initial spans of a basis. -/
theorem exists_basis_flag {K : Type u} [Field K] {n : ℕ} (F : CompleteFlag K n) :
    ∃ b : Module.Basis (Fin n) K (Fin n → K), ∀ j, b.flag j = F.step j := by
  classical
  have hdim (j : ℕ) (hj : j ≤ n) : Module.finrank K (F.stepNat j) = j := by
    rw [F.stepNat_of_le j hj]
    exact FlagVarieties.Foundations.FieldFlags.step_finrank F _
  obtain ⟨v, hv⟩ := FlagVarieties.exists_perm_isCompl_tailSpan F.stepNat F.stepNat_mono hdim
  have hcompl (j : ℕ) : IsCompl (F.stepNat j) (FlagVarieties.tailSpan v j) := by
    by_cases hj : j ≤ n
    · exact hv j hj
    · rw [F.stepNat_of_ge j (by omega)]
      have htail : FlagVarieties.tailSpan (A := K) v j = ⊥ := by
        unfold FlagVarieties.tailSpan
        have hempty : {i : Fin n | j ≤ i.val} = ∅ := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          omega
        rw [hempty, Set.image_empty, Submodule.span_empty]
      rw [htail]
      exact isCompl_top_bot
  let M := FlagVarieties.adaptedMatrix v F.stepNat hcompl
  have hM : IsUnit M.det := FlagVarieties.isUnit_det_adaptedMatrix v F.stepNat hcompl
  let L := M.toLinearEquiv' ((Matrix.isUnit_iff_isUnit_det M).mpr hM).invertible
  let b := (Pi.basisFun K (Fin n)).map L
  have hb (i : Fin n) : b i = FlagVarieties.adaptedVector v F.stepNat hcompl i := by
    simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]
    change L.toLinearMap (Pi.single i 1) = _
    rw [show L.toLinearMap = Matrix.toLin' M from Matrix.toLinearEquiv'_apply M _,
      Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  refine ⟨b, fun j => ?_⟩
  change Submodule.span K ((fun i => b i) '' {i : Fin n | i.val < j.val}) = F.step j
  rw [show (fun i => b i) = FlagVarieties.adaptedVector v F.stepNat hcompl from funext hb,
    FlagVarieties.span_adaptedVector v hcompl F.stepNat_mono, F.stepNat_fin]

end SchubertIntersections
