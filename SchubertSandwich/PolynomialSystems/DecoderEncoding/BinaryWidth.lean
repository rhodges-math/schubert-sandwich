import Mathlib.Data.Nat.Size

/-! # Width of a natural-number header field -/

namespace PolynomialSystems

/-- A binary header reserves one digit for zero. -/
theorem qeBinaryWidth_eq (n : ℕ) : n.log2 + 1 = max 1 n.size := by
  by_cases h : n = 0
  · subst n
    decide
  have hs : 1 ≤ n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
  rw [Nat.max_eq_right hs]
  apply Nat.le_antisymm
  · exact Nat.succ_le_of_lt ((Nat.log2_lt h).2 (Nat.lt_size_self n))
  · exact Nat.size_le.mpr ((Nat.log2_lt h).1 (Nat.lt_succ_self _))

end PolynomialSystems
