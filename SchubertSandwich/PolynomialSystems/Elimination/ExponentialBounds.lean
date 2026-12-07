import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Factorial.Basic

/-! # Bounding natural-number expressions by explicit powers of two -/

namespace PolynomialSystems

/-- The exponent is a capacity for a natural number. -/
abbrev WithinExponent (exponent value : ℕ) : Prop := value ≤ 2 ^ exponent

namespace WithinExponent

/-- Increasing the exponent preserves its bound. -/
theorem mono {a x b : ℕ} (h : WithinExponent a x) (hab : a ≤ b) : WithinExponent b x :=
  h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hab)

/-- Decreasing the bounded quantity preserves its bound. -/
theorem narrow {a x y : ℕ} (h : WithinExponent a x) (hy : y ≤ x) : WithinExponent a y :=
  hy.trans h

/-- A natural number is at most two raised to that number. -/
theorem self (n : ℕ) : WithinExponent n n :=
  Nat.lt_two_pow_self.le

/-- The unit fits every nonnegative binary exponent bound. -/
theorem one (n : ℕ) : WithinExponent n 1 :=
  Nat.one_le_of_lt (Nat.two_pow_pos _)

/-- Adding bounded quantities costs at most one extra exponent beyond their sum. -/
theorem add {a b x y : ℕ} (hx : WithinExponent a x) (hy : WithinExponent b y) :
    WithinExponent (max a b + 1) (x + y) := by
  have h₁ := hx.mono (le_max_left a b)
  have h₂ := hy.mono (le_max_right a b)
  unfold WithinExponent at *
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

/-- Taking a successor costs at most one additional exponent. -/
theorem succ {a x : ℕ} (hx : WithinExponent a x) : WithinExponent (a + 1) (x + 1) := by
  have h := hx.add (one a)
  rwa [max_self] at h

/-- Multiplying bounded quantities adds their exponents. -/
theorem mul {a b x y : ℕ} (hx : WithinExponent a x) (hy : WithinExponent b y) :
    WithinExponent (a + b) (x * y) := by
  unfold WithinExponent at *
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx hy

/-- Raising a bounded quantity to a power multiplies its exponent bound. -/
theorem pow {a x : ℕ} (hx : WithinExponent a x) (n : ℕ) :
    WithinExponent (a * n) (x ^ n) := by
  unfold WithinExponent at *
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hx _

/-- The factorial is bounded by a power with the exponent multiplied by the input. -/
theorem factorial {a x : ℕ} (hx : WithinExponent a x) : WithinExponent (a * x) x.factorial :=
  (hx.pow _).narrow (Nat.factorial_le_pow _)

end WithinExponent

end PolynomialSystems
