import SchubertSandwich.Paper.ConditionalDecoder.ClearedDyadicSlab

/-! # Magnitudes of the cleared coefficients in a target slab -/

noncomputable section

namespace Sandwich

private theorem targetRadix_le_one (b : ℕ) : targetRadix b ≤ 1 := by
  unfold targetRadix
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- A prefix bounded by one has cleared numerator bounded by the common denominator. -/
theorem slabClearedCenter_le {d L : ℕ} (b : ℕ) (i : Fin d) (s : ℕ) (a : Fin L → Bool)
    (h : targetPrefix b (targetCoordinateNumber i) s a ≤ 1) :
    slabClearedCenter b i s a ≤ slabDenominator b d L := by
  exact_mod_cast (slabClearedCenter_value b i s a).trans_le
    (mul_le_of_le_one_right (by positivity) h)

/-- The width is at most three times the common denominator after clearing. -/
theorem slabClearedWidth_le {d L : ℕ} (b : ℕ) (i : Fin d) {s : ℕ} (hs : s ≤ L) :
    slabClearedWidth b L i s ≤ 3 * slabDenominator b d L := by
  have h : targetRadix b ^ (targetCoordinateNumber i * s) ≤ 1 :=
    pow_le_one₀ (targetRadix_pos b).le (targetRadix_le_one b)
  have he : (slabClearedWidth b L i s : ℝ) ≤ 3 * (slabDenominator b d L : ℝ) := by
    rw [slabClearedWidth_value b L i hs]
    calc
      _ = (3 * (slabDenominator b d L : ℝ)) * (targetRadix b ^ (targetCoordinateNumber i * s)) :=
        by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h
  exact_mod_cast he

/-- Each upper squared bin bound is at most the common denominator after clearing. -/
theorem slabClearedUpperSq_le (b d L : ℕ) (m : Fin (targetRadiusExponent d L + 1)) :
    slabClearedUpperSq b d L m ≤ slabDenominator b d L := by
  have h₀ := pow_nonneg (targetRadix_pos b).le m.val
  have h₁ : targetRadix b ^ m.val ≤ 1 :=
    pow_le_one₀ (targetRadix_pos b).le (targetRadix_le_one b)
  exact_mod_cast (slabClearedUpperSq_value b d L m).trans_le
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀ h₁))

/-- The lower squared bin bound is also at most the common denominator after clearing. -/
theorem slabClearedLowerSq_le (b d L : ℕ) (m : Fin (targetRadiusExponent d L + 1)) :
    slabClearedLowerSq b d L m ≤ slabDenominator b d L := by
  let t : ℝ := if m.val < targetRadiusExponent d L then targetRadix b ^ (m.val + 1) else 0
  have h₀ : 0 ≤ t := by
    unfold t
    split
    · exact pow_nonneg (targetRadix_pos b).le _
    · rfl
  have h₁ : t ≤ 1 := by
    unfold t
    split
    · exact pow_le_one₀ (targetRadix_pos b).le (targetRadix_le_one b)
    · norm_num
  exact_mod_cast (slabClearedLowerSq_value b d L m).trans_le
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀ h₁))

/-- The exclusion radius has a cleared numerator at most the common denominator. -/
theorem slabClearedRadius_le (b d L : ℕ) :
    slabClearedRadius b d L ≤ slabDenominator b d L := by
  have h : encodedTargetRadius b d L ≤ 1 :=
    pow_le_one₀ (targetRadix_pos b).le (targetRadix_le_one b)
  exact_mod_cast (slabClearedRadius_value b d L).trans_le
    (mul_le_of_le_one_right (by positivity) h)

end Sandwich
