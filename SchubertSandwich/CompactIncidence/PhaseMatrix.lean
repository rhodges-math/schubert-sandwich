import SchubertSandwich.CompactIncidence.Frobenius
import SchubertSandwich.RationalRotations.Block
import Mathlib.Data.Fin.VecNotation

/-! # The two-by-two phase matrix

Polar rotations and their coordinate derivatives have a common diagonal/off-diagonal
shape. Its Frobenius norm is an explicit quadratic expression.
-/

noncomputable section

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

/-- A common matrix form for a real diagonal and a conjugate pair of phase entries. -/
def phaseMatrix (a b : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), -(b : ℂ) * star z; (b : ℂ) * z, (a : ℂ)]

/-- The entry table of the two-by-two phase matrix. -/
theorem phaseMatrix_apply (a b : ℝ) (z : ℂ) (i j : Fin 2) :
    phaseMatrix a b z i j = !![(a : ℂ), -(b : ℂ) * star z; (b : ℂ) * z, (a : ℂ)] i j :=
  rfl

/-- The squared norm of a phase matrix separates its radial and phase factors. -/
theorem frobenius_norm_sq_phaseMatrix (a b : ℝ) (z : ℂ) :
    ‖phaseMatrix a b z‖ ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 * ‖z‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  simp [Fin.sum_univ_two, phaseMatrix, Complex.normSq_eq_norm_sq, mul_pow]
  ring

end CompactIncidence
