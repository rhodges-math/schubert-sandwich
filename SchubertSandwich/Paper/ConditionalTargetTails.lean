import SchubertSandwich.Paper.ConditionalTargetIntervals

/-! # A prefix interval contains the unrecovered tail -/

noncomputable section

namespace Sandwich

/-- Omitting all digits before position s leaves a tail bounded by twice its
first positional weight, uniformly over the remaining digits. -/
theorem targetPrefix_tail_le {d L b s : ℕ} (hb : 0 < b) (hs : 1 ≤ s)
    (a : Fin L → Bool) (i : Fin d) :
    let J := targetCoordinateNumber i
    0 ≤ targetFromBits b a i - targetPrefix b J s a ∧
    targetFromBits b a i - targetPrefix b J s a ≤ 2 * targetRadix b ^ (J * s) := by
  dsimp only
  let J := targetCoordinateNumber i
  let ρ := targetRadix b
  let q := ρ ^ J
  let atom := fun r : Fin L => targetDigit b J (r.val + 1) (a r)
  have hρ : 0 < ρ := targetRadix_pos b
  have hr : ρ ≤ 1 / 2 := (targetRadix_antitone hb).trans_eq (by norm_num [targetRadix])
  have hJ : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
  have hq : q ≤ 1 / 2 := (show q ≤ ρ by
    simpa only [pow_one] using pow_le_pow_of_le_one hρ.le (by linarith : ρ ≤ 1) hJ).trans hr
  have hq₀ : 0 ≤ q := pow_nonneg hρ.le _
  have hq₁ : q < 1 := by linarith
  have hsum : targetFromBits b a i - targetPrefix b J s a =
      ∑ r ∈ Finset.univ.filter (fun r : Fin L => ¬ r.val + 1 < s), atom r := by
    have ht := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L))
      (fun r : Fin L => r.val + 1 < s) atom
    change targetFromBits b a i - targetPrefix b J s a = _
    change targetPrefix b J s a + _ = targetFromBits b a i at ht
    linarith [ht]
  rw [hsum]
  refine ⟨Finset.sum_nonneg (fun r _ => ?_), ?_⟩
  · unfold atom targetDigit
    split <;> positivity
  calc
    _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin L => ¬ r.val + 1 < s), q ^ (r.val + 1) := by
      apply Finset.sum_le_sum
      intro r _
      unfold atom targetDigit
      change (if a r then ρ ^ (J * (r.val + 1)) else 0) ≤ _
      rw [pow_mul]
      split
      · exact le_rfl
      · exact pow_nonneg hq₀ _
    _ = ∑ k ∈ Finset.Ico s (L + 1), q ^ k := by
      rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun k =>
        if ¬ k + 1 < s then q ^ (k + 1) else 0), ← Finset.sum_filter]
      have hset : (Finset.range L).filter (fun k => ¬ k + 1 < s) =
          Finset.Ico (s - 1) L := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hset, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      rw [show L - (s - 1) = L + 1 - s by omega]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    _ ≤ q ^ s / (1 - q) := geom_sum_Ico_le_of_lt_one hq₀ hq₁
    _ ≤ 2 * ρ ^ (J * s) := by
      rw [pow_mul]
      apply (div_le_iff₀ (by linarith : 0 < 1 - q)).mpr
      have hqs : 0 ≤ q ^ s := pow_nonneg hq₀ _
      have hp := mul_nonneg hqs (sub_nonneg.mpr hq)
      linarith

end Sandwich
