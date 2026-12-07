import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddress

/-! # Indexed bits of a signed coefficient with a compact mantissa and a binary shift -/

namespace PolynomialSystems

/-- A signed mantissa and the count of zero low-order bits. -/
structure ShiftedCoefficient where
  /-- The signed integer before the binary shift. -/
  mantissa : ℤ
  /-- The number of zero low-order bits. -/
  shift : ℕ

/-- The represented integer. -/
def ShiftedCoefficient.value (c : ShiftedCoefficient) : ℤ := c.mantissa * 2 ^ c.shift

/-- Read the sign or one magnitude bit without materializing the low-order zeroes. -/
def ShiftedCoefficient.read (c : ShiftedCoefficient) : ℕ → Bool
  | 0 => decide (c.mantissa < 0)
  | j + 1 => decide (c.shift ≤ j) && c.mantissa.natAbs.testBit (j - c.shift)

/-- The compact coefficient returns exactly the bit in the signed-magnitude encoding. -/
theorem ShiftedCoefficient.read_spec (c : ShiftedCoefficient) (j : ℕ) :
    signedCoefficientBit c.value j = c.read j := by
  have hp : (0 : ℤ) < 2 ^ c.shift := pow_pos (by decide) _
  cases j with
  | zero =>
    change decide (c.value < 0) = decide (c.mantissa < 0)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold ShiftedCoefficient.value
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg (le_of_not_gt hn) hp.le)) h
    · exact fun h => mul_neg_of_neg_of_pos h hp

  | succ j =>
    simp only [signedCoefficientBit, ShiftedCoefficient.value, ShiftedCoefficient.read,
      Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl]
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

end PolynomialSystems
