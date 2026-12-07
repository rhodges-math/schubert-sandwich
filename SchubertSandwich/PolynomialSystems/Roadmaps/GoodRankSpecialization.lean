import SchubertSandwich.PolynomialSystems.Roadmaps.GoodRank
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Specializing polynomial matrices with nonsingular minors -/

namespace PolynomialSystems

open Matrix Polynomial

variable {R K L ι κ : Type*} [CommRing R] [Field K] [Field L]

omit [CommRing R] in
/-- Multiplying every row by a nonzero scalar preserves nonsingularity
of all square minors. -/
theorem hasGoodRank_mul_rows {B : Matrix ι κ K} (hB : HasGoodRank B)
    (scale : ι → K) (hscale : ∀ i, scale i ≠ 0) :
    HasGoodRank (Matrix.of fun i j => scale i * B i j) := by
  intro n row col
  have hsub : (Matrix.of fun i j => scale i * B i j).submatrix row col =
      diagonal (fun i => scale (row i)) * B.submatrix row col := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hsub, det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hscale (row i))) (hB n row col)

end PolynomialSystems
