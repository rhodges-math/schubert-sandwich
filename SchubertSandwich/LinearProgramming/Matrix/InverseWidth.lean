import SchubertSandwich.LinearProgramming.Matrix.InverseBounds
import SchubertSandwich.LinearProgramming.Matrix.InverseFP

/-!
# Explicit polynomial working width for inverse programs

The width covers every fraction-free elimination numerator, scaled inverse numerator,
denominator and complete absolute row sum. Larger verifier widths inherit all these bounds.
-/

namespace LinearProgramming

open Complexity

/-- A common signed width for Gram inversion and all absolute inverse row sums. -/
def inverseWordWidth (d u v : ℕ) : ℕ :=
  2 * inverseMinorExp d u + v + 3 * d + 2 * u + 16

/-- The inverse minor exponent is polynomial-time from unary dimension and entry budget. -/
theorem inverseMinorExp_unary {D U : List Bool → ℕ} (hD : UnaryFn D) (hU : UnaryFn U) :
    UnaryFn fun z => inverseMinorExp (D z) (U z) := by
  have hd₂ := hD.add (UnaryFn.const 2)
  simpa only [inverseMinorExp, pow_two] using
    (hd₂.mul hd₂).add (hd₂.mul ((hD.add ((UnaryFn.const 2).mul hU)).add (UnaryFn.const 1)))

/-- The common inverse working width is polynomial-time in its unary parameters. -/
theorem inverseWordWidth_unary {D U V : List Bool → ℕ}
    (hD : UnaryFn D) (hU : UnaryFn U) (hV : UnaryFn V) :
    UnaryFn fun z => inverseWordWidth (D z) (U z) (V z) :=
  (((((UnaryFn.const 2).mul (inverseMinorExp_unary hD hU)).add hV).add
    ((UnaryFn.const 3).mul hD)).add ((UnaryFn.const 2).mul hU)).add (UnaryFn.const 16)

/-- The polynomial width satisfies the exact fraction-free elimination width condition. -/
theorem inverseWordWidth_elimination {d u v W : ℕ} (hW : inverseWordWidth d u v ≤ W) :
    (minorBound (d + 1) (inverseEntryBound d (2 ^ u)) : ℤ) ^ 2 < 2 ^ (W - 1) := by
  have he : 2 * inverseMinorExp d u + 1 ≤ W - 1 := by
    unfold inverseWordWidth at hW
    omega
  exact (inverseMinorBound_sq_lt_two_pow d u).trans_le
    (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he)

/-- Every scaled inverse numerator fits the common polynomial width. -/
theorem inverseWordWidth_num_fits {B : ℕ → ℕ → ℤ} {d u v W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (hW : inverseWordWidth d u v ≤ W) (i : ℕ) {j : ℕ}
    (hj : j < d) : Fits W (inverseNum B d D i j) := by
  apply fits_of_abs_le_two_pow (abs_inverseNum_le_two_pow hB D hD i hj)
  unfold inverseWordWidth at hW
  omega


end LinearProgramming
