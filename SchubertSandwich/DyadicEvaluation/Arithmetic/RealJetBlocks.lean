import SchubertSandwich.DyadicEvaluation.Arithmetic.RealBlocks
import SchubertSandwich.DyadicEvaluation.MatrixProducts
import SchubertSandwich.RationalRotations.JetLinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

/-!
# Realification of matrix derivative arrays

The exact real block map commutes with matrix jet multiplication and with directional Fréchet
derivatives. Entrywise real error bounds recover complex value and derivative error bounds.
-/

namespace DyadicEvaluation

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- Exact matrix realification is a continuous real-linear map. -/
noncomputable def complexRealMatrixCLM {m n : Type*} :
    Matrix m n ℂ →L[ℝ] Matrix (Fin 2 × m) (Fin 2 × n) ℝ :=
  ContinuousLinearMap.pi fun (p : Fin 2 × m) =>
    ContinuousLinearMap.pi fun (q : Fin 2 × n) =>
    let L : Matrix m n ℂ →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := fun A => A p.2 q.2
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := continuous_apply_apply p.2 q.2 }
    if p.1 = q.1 then Complex.reCLM.comp L
    else if p.1 = 0 then -(Complex.imCLM.comp L) else Complex.imCLM.comp L

/-- The continuous linear realification map has the standard real block entries. -/
theorem complexRealMatrixCLM_apply {m n : Type*} (A : Matrix m n ℂ) :
    complexRealMatrixCLM A = complexRealMatrix A := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;> rfl

end DyadicEvaluation
