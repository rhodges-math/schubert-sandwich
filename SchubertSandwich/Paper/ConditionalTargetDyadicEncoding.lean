import SchubertSandwich.Paper.ConditionalTargetCounting

/-! # The integer numerators of an encoded target -/

noncomputable section

namespace Sandwich

/-- The dyadic pair for a truth table, with a shared denominator for all target coordinates. -/
def targetDyadicPair {d L : ℕ} (b : ℕ) (a : Fin L → Bool) : TargetDyadicPair d where
  centerNum i := ∑ r : Fin L, if a r then
    2 ^ (b * (d * L - targetCoordinateNumber i * (r.val + 1))) else 0
  centerExponent := b * (d * L)
  radiusNum := 1
  radiusExponent := b * targetRadiusExponent d L

private theorem targetRadix_mul (b q : ℕ) :
    targetRadix (b * q) = targetRadix b ^ q := by
  rw [targetRadix, targetRadix, pow_mul, inv_pow]

private theorem numeratorRadix_mul {b p q : ℕ} (h : p ≤ q) :
    (2 : ℝ) ^ (b * (q - p)) * targetRadix (b * q) = targetRadix b ^ p := by
  have he : b * q = b * (q - p) + b * p := by rw [← Nat.mul_add, Nat.sub_add_cancel h]
  rw [targetRadix, he, pow_add, mul_inv_rev, ← targetRadix, targetRadix_mul]
  have hne : (2 : ℝ) ^ (b * (q - p)) ≠ 0 := by positivity
  field_simp

/-- The bit-level representation has the coordinates of (6.23) and their tolerance. -/
theorem targetDyadicPair_spec {d L : ℕ} (b : ℕ) (a : Fin L → Bool) :
    (targetDyadicPair (d := d) b a).center = targetFromBits b a ∧
      (targetDyadicPair (d := d) b a).radius = encodedTargetRadius b d L := by
  constructor
  · funext i
    unfold TargetDyadicPair.center targetDyadicPair targetFromBits
    dsimp only
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    cases a r
    · simp [targetDigit]
    simp only [targetDigit, ite_true]
    exact numeratorRadix_mul
      (Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt r.isLt))
  · simp only [TargetDyadicPair.radius, targetDyadicPair, Nat.cast_one, one_mul,
      targetRadix_mul, encodedTargetRadius]

end Sandwich
