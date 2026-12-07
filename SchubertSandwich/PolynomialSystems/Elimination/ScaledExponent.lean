import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Coefficient widths linear in the original width -/

namespace PolynomialSystems

/-- The multiplier depends only on the shape, while the original width is an
independent parameter. -/
abbrev ScaledExponent (W C value : ℕ) : Prop := WithinExponent ((W + 1) * C) value

namespace ScaledExponent

/-- An unscaled bound gives a scaled bound with zero input-width multiplier. -/
theorem ofWithin {W C v : ℕ} (h : WithinExponent C v) : ScaledExponent W C v :=
  h.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Either factor in a scaled exponent can be increased. -/
theorem mono {W A B v : ℕ} (h : ScaledExponent W A v) (hAB : A ≤ B) : ScaledExponent W B v :=
  WithinExponent.mono h (Nat.mul_le_mul_left _ hAB)

/-- A smaller quantity satisfies the same scaled exponent bound. -/
theorem narrow {W A x y : ℕ} (h : ScaledExponent W A x) (hxy : y ≤ x) : ScaledExponent W A y :=
  WithinExponent.narrow h hxy

/-- The weight of a sum fits a sum of scaled exponent bounds. -/
theorem add {W A B x y : ℕ} (hx : ScaledExponent W A x) (hy : ScaledExponent W B y) :
    ScaledExponent W (A + B + 1) (x + y) := by
  apply (WithinExponent.add hx hy).mono
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add
  · exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · exact Nat.succ_pos _

/-- Taking the successor preserves the width multiplier and adds one to the constant exponent. -/
theorem succ {W A x : ℕ} (hx : ScaledExponent W A x) : ScaledExponent W (A + 1) (x + 1) := by
  apply (WithinExponent.succ hx).mono
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_left (Nat.succ_pos _) _

/-- For a product, the width multipliers and additive exponents add separately. -/
theorem mul {W A B x y : ℕ} (hx : ScaledExponent W A x) (hy : ScaledExponent W B y) :
    ScaledExponent W (A + B) (x * y) := by
  change WithinExponent ((W + 1) * (A + B)) (x * y)
  rw [Nat.mul_add]
  exact WithinExponent.mul hx hy

/-- Taking a power multiplies both parts of the scaled exponent. -/
theorem pow {W A x : ℕ} (hx : ScaledExponent W A x) (n : ℕ) :
    ScaledExponent W (A * n) (x ^ n) := by
  simpa only [Nat.mul_assoc] using WithinExponent.pow hx n

/-- The maximum fits the two componentwise larger exponent parts. -/
theorem max {W A B x y : ℕ} (hx : ScaledExponent W A x) (hy : ScaledExponent W B y) :
    ScaledExponent W (A + B) (max x y) :=
  max_le (hx.mono (Nat.le_add_right _ _)) (hy.mono (Nat.le_add_left _ _))

end ScaledExponent

end PolynomialSystems
