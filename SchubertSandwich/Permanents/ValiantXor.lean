import SchubertSandwich.Permanents.SignedPermanentExpansion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The signed XOR port gadget

The four internal vertices cancel when neither or both ports are used. Exactly one matched port
has total weight two, while a crossed input-output pairing has total weight zero.
-/

namespace Permanents

/-- The signed four-vertex matrix whose two external ports occupy the first two indices. -/
def xorPortMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 1, 1, 1; 1, 1, 1, -1]

/-- Every entry of the port block is zero, one or minus one. -/
theorem xorPortMatrix_abs_le (row column : Fin 4) : |xorPortMatrix row column| ≤ 1 := by
  fin_cases row <;> fin_cases column <;> norm_num [xorPortMatrix]

/-- With no external port used, the internal cycle covers cancel. -/
theorem xorPortMatrix_permanent : Matrix.permanent xorPortMatrix = 0 := by
  norm_num [permanent_expand_zero, Fin.sum_univ_succ, Matrix.permanent_isEmpty,
    xorPortMatrix, Matrix.submatrix, Equiv.swap_apply_def]

/-- Using both external ports also leaves a zero permanent. -/
theorem xorPortMatrix_both :
    Matrix.permanent (xorPortMatrix.submatrix
      (Fin.natAdd 2 : Fin 2 → Fin 4) (Fin.natAdd 2 : Fin 2 → Fin 4)) = 0 := by
  norm_num [permanent_expand_zero, Fin.sum_univ_succ, Matrix.permanent_isEmpty,
    xorPortMatrix, Matrix.submatrix, Equiv.swap_apply_def]

/-- A matched single port contributes two, and every crossed single port cancels. -/
theorem xorPortMatrix_single (row col : Fin 2) :
    Matrix.permanent (xorPortMatrix.submatrix
      (Fin.succAbove (Fin.castAdd 2 row)) (Fin.succAbove (Fin.castAdd 2 col))) =
        if row = col then 2 else 0 := by
  fin_cases row <;> fin_cases col <;>
    norm_num [permanent_expand_zero, Fin.sum_univ_succ, Matrix.permanent_isEmpty,
      xorPortMatrix, Matrix.submatrix, Equiv.swap_apply_def, Fin.succAbove]

end Permanents
