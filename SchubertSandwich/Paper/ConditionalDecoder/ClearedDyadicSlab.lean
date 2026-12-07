import SchubertSandwich.Paper.ConditionalTargetPrefixBits

/-! # Clearing all unscaled slab coefficients by binary shifts -/

noncomputable section

namespace Sandwich

/-- The common denominator exponent in units of the radix. It also clears squared bin bounds. -/
def slabShiftBudget (d L : ℕ) : ℕ := 2 * targetRadiusExponent d L

/-- Shift a numerator to the common denominator by the difference of the exponents. -/
def shiftedDyadicNumerator (b degree exponent numerator : ℕ) : ℕ :=
  numerator <<< (b * (degree - exponent))

/-- Shifting a numerator represents multiplication of its dyadic value by the common denominator. -/
theorem shiftedDyadicNumerator_value (b numerator : ℕ) {degree exponent : ℕ}
    (h : exponent ≤ degree) :
    (shiftedDyadicNumerator b degree exponent numerator : ℝ) =
      (2 : ℝ) ^ (b * degree) * (numerator * targetRadix (b * exponent)) := by
  have he : b * degree = b * (degree - exponent) + b * exponent := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h]
  unfold shiftedDyadicNumerator targetRadix
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he, pow_add]
  have hne : (2 : ℝ) ^ (b * exponent) ≠ 0 := by positivity
  field_simp [hne]

/-- Reading a cleared coefficient only subtracts the known shift from its requested bit index. -/
theorem shiftedDyadicNumerator_bit (b degree exponent numerator j : ℕ) :
    (shiftedDyadicNumerator b degree exponent numerator).testBit j =
      (decide (b * (degree - exponent) ≤ j) &&
        numerator.testBit (j - b * (degree - exponent))) := by
  rw [shiftedDyadicNumerator, Nat.testBit_shiftLeft]

private theorem radix_mul_eq_pow (b e : ℕ) : targetRadix (b * e) = targetRadix b ^ e := by
  unfold targetRadix
  rw [pow_mul, inv_pow]

/-- The common denominator for a fixed rank and table length. -/
def slabDenominator (b d L : ℕ) : ℕ := 2 ^ (b * slabShiftBudget d L)

/-- The prefix numerator, shifted to the common denominator of the slab. -/
def slabClearedCenter {d L : ℕ} (b : ℕ) (i : Fin d) (s : ℕ) (a : Fin L → Bool) : ℕ :=
  shiftedDyadicNumerator b (slabShiftBudget d L) (d * L) (targetPrefixNumerator b i s a)

/-- The prefix center cleared by the common denominator. -/
theorem slabClearedCenter_value {d L : ℕ} (b : ℕ) (i : Fin d) (s : ℕ) (a : Fin L → Bool) :
    (slabClearedCenter b i s a : ℝ) =
      (slabDenominator b d L : ℝ) * targetPrefix b (targetCoordinateNumber i) s a := by
  have h : d * L ≤ slabShiftBudget d L := by
    unfold slabShiftBudget targetRadiusExponent
    nlinarith [Nat.zero_le (d * L)]
  unfold slabClearedCenter slabDenominator
  rw [shiftedDyadicNumerator_value _ _ h, Nat.cast_pow, Nat.cast_ofNat, targetPrefixNumerator_value]

/-- A cleared prefix coefficient reads at most one entry before the current position. -/
theorem slabClearedCenter_bit {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (s j : ℕ) (a : Fin L → Bool) :
    (slabClearedCenter b i s a).testBit j =
      (decide (b * (slabShiftBudget d L - d * L) ≤ j) &&
        (targetPrefixAddress b i s (j - b * (slabShiftBudget d L - d * L))).elim false a) := by
  rw [slabClearedCenter, shiftedDyadicNumerator_bit, targetPrefixNumerator_read hb]

/-- The slab half width, cleared by the common denominator. -/
def slabClearedWidth {d : ℕ} (b L : ℕ) (i : Fin d) (s : ℕ) : ℕ :=
  shiftedDyadicNumerator b (slabShiftBudget d L) (targetCoordinateNumber i * s) 3

/-- The cleared width is a fixed shift of the two-bit constant three. -/
theorem slabClearedWidth_value {d : ℕ} (b L : ℕ) (i : Fin d) {s : ℕ} (hs : s ≤ L) :
    (slabClearedWidth b L i s : ℝ) = (slabDenominator b d L : ℝ) *
      (3 * targetRadix b ^ (targetCoordinateNumber i * s)) := by
  have hdim : targetCoordinateNumber i ≤ d := Nat.succ_le_of_lt i.isLt
  have h : targetCoordinateNumber i * s ≤ slabShiftBudget d L := by
    refine (Nat.mul_le_mul hdim hs).trans ?_
    unfold slabShiftBudget targetRadiusExponent
    nlinarith [Nat.zero_le (d * L)]
  unfold slabClearedWidth slabDenominator
  rw [shiftedDyadicNumerator_value _ _ h, radix_mul_eq_pow, Nat.cast_pow, Nat.cast_ofNat]
  norm_cast

/-- The upper squared bound at the given normal bin, cleared by the common denominator. -/
def slabClearedUpperSq (b d L : ℕ) (m : Fin (targetRadiusExponent d L + 1)) : ℕ :=
  shiftedDyadicNumerator b (slabShiftBudget d L) (2 * m.val) 1

/-- The upper bin bound squared clears as one shifted bit. -/
theorem slabClearedUpperSq_value (b d L : ℕ) (m : Fin (targetRadiusExponent d L + 1)) :
    (slabClearedUpperSq b d L m : ℝ) = (slabDenominator b d L : ℝ) *
      (targetRadix b ^ m.val) ^ 2 := by
  have h : 2 * m.val ≤ slabShiftBudget d L := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ m.isLt)
  unfold slabClearedUpperSq slabDenominator
  rw [shiftedDyadicNumerator_value _ _ h, radix_mul_eq_pow]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul, ← pow_mul, Nat.mul_comm 2 m.val]

/-- The lower squared bound, or zero in the final normal bin. -/
def slabClearedLowerSq (b d L : ℕ) (m : Fin (targetRadiusExponent d L + 1)) : ℕ :=
  if m.val < targetRadiusExponent d L then
    shiftedDyadicNumerator b (slabShiftBudget d L) (2 * (m.val + 1)) 1 else 0

/-- The lower bin bound squared clears as one shifted bit or zero. -/
theorem slabClearedLowerSq_value (b d L : ℕ) (m : Fin (targetRadiusExponent d L + 1)) :
    (slabClearedLowerSq b d L m : ℝ) = (slabDenominator b d L : ℝ) *
      (if m.val < targetRadiusExponent d L then targetRadix b ^ (m.val + 1) else 0) ^ 2 := by
  unfold slabClearedLowerSq
  split_ifs with hm
  · have h : 2 * (m.val + 1) ≤ slabShiftBudget d L :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hm)
    unfold slabDenominator
    rw [shiftedDyadicNumerator_value _ _ h, radix_mul_eq_pow]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul,
      ← pow_mul, Nat.mul_comm 2 (m.val + 1)]
  · simp

/-- The exclusion radius, cleared by the common denominator. -/
def slabClearedRadius (b d L : ℕ) : ℕ :=
  shiftedDyadicNumerator b (slabShiftBudget d L) (targetRadiusExponent d L) 1

/-- The exclusion radius clears as one shifted bit. -/
theorem slabClearedRadius_value (b d L : ℕ) :
    (slabClearedRadius b d L : ℝ) =
      (slabDenominator b d L : ℝ) * encodedTargetRadius b d L := by
  have h : targetRadiusExponent d L ≤ slabShiftBudget d L := by unfold slabShiftBudget; omega
  unfold slabClearedRadius slabDenominator encodedTargetRadius
  rw [shiftedDyadicNumerator_value _ _ h, radix_mul_eq_pow]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul]

end Sandwich
