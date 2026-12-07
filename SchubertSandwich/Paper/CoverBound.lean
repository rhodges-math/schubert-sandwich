import SchubertSandwich.Paper.Parameters
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! # The integer and real derivative bounds -/

namespace Sandwich

/-- The integer cover constant casts to the real constant in the analytic bounds. -/
theorem coverBound_cast (n : ℕ) :
    (coverBound n : ℝ) = 10 ^ 6 * (coordinateDimension n : ℝ) ^ 3 := by
  norm_num [coverBound]

end Sandwich
