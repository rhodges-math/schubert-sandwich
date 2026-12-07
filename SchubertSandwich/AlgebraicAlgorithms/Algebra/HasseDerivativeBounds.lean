import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Size

/-! # Division by the derivative order factorial is exact and has bounded operands -/

namespace PolynomialSystems

open Polynomial

/-- Both operands of the exact normalizing division fit under this bit exponent. -/
def hasseOperandBound (degree order coefficientWidth : ℕ) : ℕ :=
  max (order.size * order) (degree.size * order + coefficientWidth)

/-- The natural factorial bound also covers order zero. -/
theorem factorial_le_two_pow_hasseOperandBound (degree order coefficientWidth : ℕ) :
    order.factorial ≤ 2 ^ (hasseOperandBound degree order coefficientWidth) := by
  have hOrder : order ≤ 2 ^ order.size := (Nat.size_le.mp le_rfl).le
  calc
    order.factorial ≤ order ^ order := Nat.factorial_le_pow _
    _ ≤ (2 ^ order.size) ^ order := Nat.pow_le_pow_left hOrder _
    _ = 2 ^ (order.size * order) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2 ^ (hasseOperandBound degree order coefficientWidth) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)

end PolynomialSystems
