import SchubertSandwich.Paper.ConditionalTargetDecoding
import SchubertSandwich.Paper.ConditionalTargetAdvanceBounds

/-! # Section 6.3 endpoint rounding and digit parity -/

noncomputable section

namespace Sandwich

open Finset
open scoped BigOperators

private theorem radix_pow (b p : ℕ) :
    targetRadix b ^ p = ((2 : ℝ) ^ (b * p))⁻¹ := by
  rw [targetRadix, inv_pow, pow_mul]

private theorem scale_radix_after {b p q : ℕ} (h : p ≤ q) :
    (2 : ℝ) ^ (b * p) * targetRadix b ^ q = targetRadix b ^ (q - p) := by
  have hsplit : targetRadix b ^ q = targetRadix b ^ p * targetRadix b ^ (q - p) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  rw [hsplit, ← mul_assoc, radix_pow, mul_inv_cancel₀ (by positivity), one_mul]

private theorem scale_radix_before {b p q : ℕ} (h : q ≤ p) :
    (2 : ℝ) ^ (b * p) * targetRadix b ^ q = (2 : ℝ) ^ (b * (p - q)) := by
  have hsplit : b * p = b * (p - q) + b * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h]
  rw [hsplit, pow_add, mul_assoc, radix_pow, mul_inv_cancel₀ (by positivity), mul_one]

private def pastInteger {L : ℕ} (b j : ℕ) (a : Fin L → Bool) (r : Fin L) : ℤ :=
  2 * (∑ s : Fin L, if s.val < r.val ∧ a s = true then
    (2 : ℤ) ^ (b * (j * (r.val - s.val)) - 1) else 0) +
      if a r then 1 else 0

private def futureTail {L : ℕ} (b j : ℕ) (a : Fin L → Bool) (r : Fin L) : ℝ :=
  ∑ s : Fin L, if r.val < s.val ∧ a s = true then
    (targetRadix b ^ j) ^ (s.val - r.val) else 0

private theorem scaledTarget_split {L d b : ℕ} (hb : 0 < b) (a : Fin L → Bool)
    (j : Fin d) (r : Fin L) :
    let J := targetCoordinateNumber j
    (2 : ℝ) ^ (b * (J * (r.val + 1))) * targetFromBits b a j =
      (pastInteger b J a r : ℝ) + futureTail b J a r := by
  let J := targetCoordinateNumber j
  have hJ : 0 < J := Nat.succ_pos _
  change (2 : ℝ) ^ (b * (J * (r.val + 1))) * targetFromBits b a j =
    (pastInteger b J a r : ℝ) + futureTail b J a r
  unfold targetFromBits pastInteger futureTail
  rw [Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum]
  rw [show (if a r then 1 else 0 : ℝ) =
      ∑ s : Fin L, (if s = r then (if a r then 1 else 0 : ℝ) else 0 : ℝ) by
    rw [Finset.sum_ite_eq']; simp]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hbefore : J * (r.val + 1) - J * (s.val + 1) = J * (r.val - s.val) := by
    rw [← Nat.mul_sub_left_distrib, Nat.add_sub_add_right]
  have hafter : J * (s.val + 1) - J * (r.val + 1) = J * (s.val - r.val) := by
    rw [← Nat.mul_sub_left_distrib, Nat.add_sub_add_right]
  rcases lt_trichotomy s.val r.val with hlo | hm | hhi
  · have hne : s ≠ r := fun he => hlo.ne (congrArg Fin.val he)
    simp only [hlo, hne, not_lt_of_gt hlo, true_and, false_and, ite_false, add_zero]
    cases a s
    · simp [targetDigit]
    have hpos : 0 < b * (J * (r.val - s.val)) :=
      Nat.mul_pos hb (Nat.mul_pos hJ (Nat.sub_pos_of_lt hlo))
    simp only [targetDigit, ite_true]
    rw [scale_radix_before (Nat.mul_le_mul_left J (Nat.succ_le_succ hlo.le)), hbefore]
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  · have hsr : s = r := Fin.ext hm
    subst s
    simp only [lt_irrefl, false_and, ite_false, mul_zero, zero_add, ite_true]
    cases a r
    · simp [targetDigit]
    simp only [targetDigit, ite_true]
    rw [scale_radix_after (le_refl (J * (r.val + 1))), Nat.sub_self, pow_zero, add_zero]
  · have hne : s ≠ r := fun he => hhi.ne (congrArg Fin.val he.symm)
    simp only [hhi, not_lt_of_gt hhi, hne, true_and, false_and, ite_false, mul_zero, zero_add,
      add_zero]
    cases a s
    · simp [targetDigit]
    simp only [targetDigit, ite_true]
    rw [scale_radix_after (Nat.mul_le_mul_left J (Nat.succ_le_succ hhi.le)), hafter, pow_mul]

private theorem futureTail_le {L b j : ℕ} (a : Fin L → Bool) (r : Fin L)
    (hq₀ : 0 ≤ targetRadix b ^ j) (hq₁ : targetRadix b ^ j < 1) :
    0 ≤ futureTail b j a r ∧ futureTail b j a r ≤ (targetRadix b ^ j) /
      (1 - targetRadix b ^ j) := by
  let q := targetRadix b ^ j
  unfold futureTail
  refine ⟨Finset.sum_nonneg (fun s _ => ?_), ?_⟩
  · split <;> positivity
  calc
    ∑ s : Fin L, (if r.val < s.val ∧ a s = true then q ^ (s.val - r.val) else 0)
        ≤ ∑ s : Fin L, (if r.val < s.val then q ^ (s.val - r.val) else 0) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases h : r.val < s.val
      · simp only [h, true_and, ite_true]
        split
        · exact le_rfl
        · exact pow_nonneg hq₀ _
      · simp [h]
    _ = ∑ k ∈ Finset.Ico (r.val + 1) L, q ^ (k - r.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        if r.val < k then q ^ (k - r.val) else 0), ← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    _ = ∑ k ∈ Finset.Ico 1 (L - r.val), q ^ k := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      rw [show L - (r.val + 1) = L - r.val - 1 by omega]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      omega
    _ ≤ q / (1 - q) := by
      simpa only [pow_one] using geom_sum_Ico_le_of_lt_one (m := 1) (n := L - r.val) hq₀ hq₁

/-- A single endpoint estimate recovers any digit whose place meets the paper's error bounds. -/
theorem targetDecodeRoundedParity {d L b : ℕ} (hb : 4 ≤ b)
    (a : Fin L → Bool) (j : Fin d) (r : Fin L) (e e' : ℝ)
    (he : e ≤ targetFromBits b a j)
    (hwidth : targetFromBits b a j - e ≤ targetRadix b ^ (targetCoordinateNumber j *
      (r.val + 1) + 2))
    (happrox : |e' - e| ≤ targetRadix (b * d * L + 5)) :
    let y := (2 : ℝ) ^ (b * targetCoordinateNumber j * (r.val + 1)) * e'
    |y - (round y : ℝ)| < 1 / 2 ∧ round y % 2 = (if a r then 1 else 0) := by
  let J := targetCoordinateNumber j
  let R := r.val + 1
  let S : ℝ := 2 ^ (b * (J * R))
  let t := targetFromBits b a j
  let ρ := targetRadix b
  let q := ρ ^ J
  let N := pastInteger b J a r
  let tail := futureTail b J a r
  have hS : 0 < S := by unfold S; positivity
  have hρ : 0 < ρ := targetRadix_pos _
  have hp : ρ ≤ 1 / 16 := (targetRadix_antitone hb).trans_eq (by norm_num [targetRadix])
  have hJ : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le _)
  have hq : q ≤ ρ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hρ.le (by linarith : ρ ≤ 1) hJ
  have hq₀ : 0 ≤ q := pow_nonneg hρ.le _
  have hq₁ : q < 1 := by linarith
  have ht := futureTail_le a r hq₀ hq₁
  have htail : 0 ≤ tail ∧ tail ≤ 1 / 15 := by
    have hconst : q / (1 - q) ≤ 1 / 15 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - q)).2
      linarith
    exact ⟨ht.1, ht.2.trans hconst⟩
  have hsplit : S * t = (N : ℝ) + tail :=
    scaledTarget_split (by omega : 0 < b) a j r
  have hwidth₀ : |S * e - S * t| ≤ ρ ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hS, abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
    refine (mul_le_mul_of_nonneg_left hwidth hS.le).trans_eq ?_
    change (2 : ℝ) ^ (b * (J * R)) * targetRadix b ^ (J * R + 2) = _
    rw [scale_radix_after (by omega : J * R ≤ J * R + 2), Nat.add_sub_cancel_left]
  have hideal : S * targetRadix (b * d * L + 5) ≤ 1 / 32 := by
    have hJR : J * R ≤ d * L :=
      Nat.mul_le_mul (Nat.succ_le_of_lt j.isLt) (Nat.succ_le_of_lt r.isLt)
    have hpower : b * (J * R) ≤ b * d * L := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left b hJR
    calc
      _ ≤ (2 : ℝ) ^ (b * d * L) * targetRadix (b * d * L + 5) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpower)
          (targetRadix_pos _).le
      _ = 1 / 32 := by
        rw [targetRadix, pow_add]
        field_simp
        norm_num
  have herror : |S * e' - S * e| ≤ 1 / 32 := by
    rw [← mul_sub, abs_mul, abs_of_pos hS]
    exact (mul_le_mul_of_nonneg_left happrox hS.le).trans hideal
  have hρsq : ρ ^ 2 ≤ 1 / 256 := by
    nlinarith [sq_nonneg ρ, mul_nonneg hρ.le (show 0 ≤ 1 / 16 - ρ by linarith)]
  have hnear : |S * e' - (N : ℝ)| < 1 / 2 := by
    have hsum : S * e' - (N : ℝ) = (S * e' - S * e) + (S * e - S * t) + tail := by
      linarith only [hsplit]
    rw [hsum]
    apply (abs_add_le _ _).trans_lt
    have hpair := (abs_add_le (S * e' - S * e) (S * e - S * t)).trans
      (add_le_add herror hwidth₀)
    rw [abs_of_nonneg htail.1]
    linarith [htail.2]
  have hround : round (S * e') = N := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hnear
    exact round_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hparity : N % 2 = (if a r then 1 else 0) := by
    unfold N pastInteger
    split <;> omega
  rw [Nat.mul_assoc]
  change |S * e' - (round (S * e') : ℝ)| < 1 / 2 ∧
    round (S * e') % 2 = (if a r then 1 else 0)
  rw [hround]
  exact ⟨hnear, hparity⟩

/-- The prescribed endpoint precision recovers a whole block in the large-gap case. -/
theorem targetDecodingRule_spec : TargetDecodingRule := by
  intro d L b s g hd _ hb _ _ m j a hm
  dsimp only
  constructor
  · intro hgap
    exact ite_eq_left hgap
  · intro hgap
    have hq : targetAdvanceLength d L s g = min (L - s + 1) (g / (2 * d)) :=
      ite_eq_right (not_lt_of_ge hgap)
    have hpos : 0 < targetAdvanceLength d L s g := by
      exact (targetAdvance_valid (L := L) (s := s) (g := g) (by omega : 0 < d)).1
    refine ⟨hq, hpos, ?_⟩
    intro r hrs hrq
    have hm' : m ≤ d * L := (Nat.le_add_right _ _).trans hm
    obtain ⟨hpos, hsize, hradius, hwidth⟩ :=
      targetDecodingBlock_bounds (b := b) hd hgap j r hrs hrq hm'
    refine ⟨hpos, hsize, hradius, hwidth, ?_⟩
    intro e e' he hinterval happrox
    simpa only [Nat.mul_assoc] using
      targetDecodeRoundedParity hb a j r e e' he (hinterval.trans hwidth) happrox

end Sandwich
