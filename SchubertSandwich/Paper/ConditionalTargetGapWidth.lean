import SchubertSandwich.Paper.ConditionalTargetIntervals
import SchubertSandwich.Paper.ConditionalTargetScores

/-! # The width of a target prefix interval -/

noncomputable section

namespace Sandwich

private theorem weighted_target_tail_le {d b s : ℕ}
    (m : Fin d → ℕ) (j : Fin d)
    (r : ℕ) (h : ∀ i ≠ j, r ≤ m i + targetCoordinateNumber i * s) :
    (∑ i ∈ Finset.univ.erase j,
      targetRadix b ^ m i * (3 * targetRadix b ^ (targetCoordinateNumber i * s))) ≤
      (d : ℝ) * (3 * targetRadix b ^ r) := by
  let ρ := targetRadix b
  have hρ : 0 < ρ := targetRadix_pos b
  have hb : ρ ≤ 1 := by simpa [ρ, targetRadix] using targetRadix_antitone b.zero_le
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase j, 3 * ρ ^ r := by
      apply Finset.sum_le_sum
      intro i hi
      have hle := pow_le_pow_of_le_one hρ.le hb (h i (Finset.mem_erase.mp hi).1)
      have he : ρ ^ m i * (3 * ρ ^ (targetCoordinateNumber i * s)) =
          3 * ρ ^ (m i + targetCoordinateNumber i * s) := by rw [pow_add]; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hle (by norm_num)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_le_univ (s := Finset.univ.erase j)).trans_eq (Fintype.card_fin _)

private theorem gap_power_div {b K m v : ℕ} (hm : m ≤ K) :
    let ρ := targetRadix b
    let r := min K (m + v)
    (2 : ℝ) ^ b * ρ ^ r / ρ ^ (m + 1) =
      ρ ^ (((min (K - m) v : ℕ) : ℤ) - 2) := by
  dsimp only
  let ρ := targetRadix b
  let r := min K (m + v)
  have hρ : ρ ≠ 0 := (targetRadix_pos b).ne'
  have hinv : (2 : ℝ) ^ b = ρ ^ (-1 : ℤ) := by simp [ρ, targetRadix]
  rw [hinv]
  change (ρ ^ (-1 : ℤ)) * ρ ^ r / ρ ^ (m + 1) =
    ρ ^ (((min (K - m) v : ℕ) : ℤ) - 2)
  rw [← zpow_natCast ρ r, ← zpow_natCast ρ (m + 1)]
  rw [← zpow_add₀ hρ, ← zpow_sub₀ hρ]
  congr 1
  unfold r
  omega

/-- Absorbing the uniform path bound into the radix gives the gap bound (6.29). -/
theorem targetGapEstimate_spec : TargetGapEstimate := by
  intro n L b s hn hL hb hs hsL a m j hj C hC
  dsimp only
  intro hm p q hp
  let d := 2 * (n * n)
  let K := targetRadiusExponent d L
  let ρ := targetRadix b
  let m' : Fin d → ℕ := fun i => (m i).val
  let g := targetScoreGap m' s
  let J := targetCoordinateNumber j
  let r := min K (m' j + (J * s + g))
  have hd : 2 ≤ d := by dsimp [d]; nlinarith
  have hρ : 0 < ρ := targetRadix_pos b
  have hρ₁ : ρ ≤ 1 := by simpa [ρ, targetRadix] using targetRadix_antitone b.zero_le
  obtain ⟨j', i', rest, he, _, _, _, _, hsecond⟩ := firstTwoTargetScores hd m' s
  change j ∈ (targetScoreOrder m' s).head? at hj
  rw [he] at hj
  have hj' : j' = j := by simpa using hj
  subst j'
  have hbound (i : Fin d) (hi : i ≠ j) : r ≤ m' i + targetCoordinateNumber i * s :=
    (min_le_right _ _).trans (by simpa [r, g, targetScore, J, Nat.add_assoc] using hsecond i hi)
  have hsum := weighted_target_tail_le (b := b) m' j r hbound
  have hτ : ρ ^ K ≤ ρ ^ r := pow_le_pow_of_le_one hρ.le hρ₁ (min_le_left _ _)
  have hsumall : ρ ^ K + (∑ i ∈ Finset.univ.erase j,
        ρ ^ m' i * (3 * ρ ^ (targetCoordinateNumber i * s))) ≤
      3 * ((d : ℝ) + 1) * ρ ^ r := by
    have h3 : 0 ≤ ρ ^ r := pow_nonneg hρ.le _
    linarith [add_le_add hτ hsum]
  have hCreal : 3 * ((d : ℝ) + 1) * (C : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hC
  have hden : 0 < ρ ^ (m' j + 1) := pow_pos hρ _
  have hwidth : (targetPrefixSlab b s a m j).widthBound (C : ℝ) (encodedTargetRadius b d L) ≤
      targetGapWidth b K (m' j) J s g := by
    unfold TargetSlab.widthBound targetPrefixSlab encodedTargetRadius
    simp only [ite_eq_left hm]
    change (C : ℝ) / ρ ^ (m' j + 1) * (ρ ^ K + ∑ i ∈ Finset.univ.erase j,
      ρ ^ m' i * (3 * ρ ^ (targetCoordinateNumber i * s))) ≤ _
    calc
      _ ≤ (C : ℝ) / ρ ^ (m' j + 1) * (3 * ((d : ℝ) + 1) * ρ ^ r) :=
        mul_le_mul_of_nonneg_left hsumall (by positivity)
      _ = (3 * ((d : ℝ) + 1) * (C : ℝ)) * ρ ^ r / ρ ^ (m' j + 1) := by ring
      _ ≤ (2 : ℝ) ^ b * ρ ^ r / ρ ^ (m' j + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCreal (by positivity)) hden.le
      _ = _ := gap_power_div hm.le
  exact hp.trans hwidth

end Sandwich
