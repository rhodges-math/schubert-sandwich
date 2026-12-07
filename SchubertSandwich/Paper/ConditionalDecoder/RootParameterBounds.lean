import Mathlib.Data.Nat.Size

/-! # Binary lengths of the elimination and root-reading parameters -/

namespace Sandwich

/-- Adding two binary naturals needs at most one bit beyond the longer field. -/
theorem size_add_bound (u v : ℕ) :
    (u + v).size ≤ max u.size v.size + 1 := by
  have h₁ := Nat.lt_of_lt_of_le (Nat.lt_size_self u)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_max_left u.size v.size))
  have h₂ := Nat.lt_of_lt_of_le (Nat.lt_size_self v)
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_max_right u.size v.size))
  apply Nat.size_le.mpr
  rw [Nat.pow_succ]
  omega

/-- Multiplication uses at most the sum of the two binary widths. -/
theorem size_multiply_bound (u v : ℕ) : (u * v).size ≤ u.size + v.size := by
  apply Nat.size_le.mpr
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self u) (Nat.lt_size_self v)

end Sandwich
