import SchubertSandwich.Paper.TargetPrefix.Pivot
import SchubertSandwich.Paper.ConditionalBox.ExceptionalNormals
import SchubertSandwich.Paper.ConditionalTargetDecoding

/-! # The bins, intervals and pivot of a target slab -/

namespace Sandwich

open Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

/-- The normal bins of (6.25), expressed directly as binary place values. -/
theorem targetMagnitudeBin_binary (b d L : ℕ) (m : Fin (4 * d * (L + 2) + 1)) :
    targetMagnitudeBin b (4 * d * (L + 2)) m.val =
      if m.val < 4 * d * (L + 2) then
        Icc (((2 : ℝ) ^ (b * (m.val + 1)))⁻¹) (((2 : ℝ) ^ (b * m.val))⁻¹)
      else Icc 0 (encodedTargetRadius b d L) := by
  have hpow (r : ℕ) : targetRadix b ^ r = ((2 : ℝ) ^ (b * r))⁻¹ := by
    rw [targetRadix, inv_pow, ← pow_mul]
  unfold targetMagnitudeBin
  split_ifs with h
  · rw [hpow, hpow]
  · have hm : m.val = 4 * d * (L + 2) := by have := m.isLt; omega
    rw [hm]
    rfl

/-- The interval in (6.26) is centered at the already known prefix with the prescribed
half-length on both sides. -/
theorem targetPrefixInterval_binary {d L : ℕ} (b s : ℕ) (a : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot i : Fin d) :
    let slab := targetPrefixSlab b s a m pivot
    let c := ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val + 1 < s),
      (if a r then (1 : ℝ) else 0) * ((2 : ℝ) ^ (b * (i.val + 1) * (r.val + 1)))⁻¹
    let h := 3 * ((2 : ℝ) ^ (b * (i.val + 1) * s))⁻¹
    Icc (slab.center i - slab.halfWidth i) (slab.center i + slab.halfWidth i) =
      Icc (c - h) (c + h) := by
  intro slab c h
  have hb (r : ℕ) : targetRadix b ^ (targetCoordinateNumber i * r) =
      ((2 : ℝ) ^ (b * (i.val + 1) * r))⁻¹ := by
    rw [targetRadix, inv_pow, ← pow_mul, Nat.mul_assoc, targetCoordinateNumber]
  have hc : slab.center i = c := by
    unfold c
    change targetPrefix b _ _ _ = _
    unfold targetPrefix
    apply Finset.sum_congr rfl
    intro r _
    rw [targetDigit, hb]
    cases a r <;> simp
  have hw : slab.halfWidth i = h := by
    change 3 * targetRadix b ^ (targetCoordinateNumber i * s) = h
    rw [hb]
  rw [hc, hw]

/-- A target within the exceptional neighborhood has a chart point, a normal and bins. -/
theorem targetAdmissibleChartWithBins {n L b : ℕ} (hn : 2 ≤ n) (hb : 0 < b)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v) (t : Fin d[n] → ℝ)
    (hnear : NearPolarExceptional u v w bal (encodedTargetRadius b d[n] L) t) :
    let τ := encodedTargetRadius b d[n] L
    ∃ (chart : TargetChart n) (x : chart.Free → ℝ), x ∈ chart.domain ∧
      ‖chart.map u v w bal x - t‖ ≤ τ ∧
      ∃ η, chart.AdmissibleNormal (chart.map u v w bal) x τ η ∧
        ∃ m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1),
          (∀ i, |η i| ∈ targetMagnitudeBin b (targetRadiusExponent d[n] L) (m i).val) ∧
          ∃ i, (m i).val = 0 := by
  classical
  have hτ : 0 < encodedTargetRadius b d[n] L := pow_pos (targetRadix_pos _) _
  obtain ⟨chart, x, hx, hclose, η, normal⟩ := targetChartAdmissibleNormal_spec hn u v w bal hτ hnear
  exact ⟨chart, x, hx, hclose, η, normal, targetAdmissibleNormalBins_spec hb chart normal⟩

/-- The least-index pivot minimizes the weighted score. Each bin upper bound controls
the product of the normal magnitude and the current digit's place value. -/
theorem targetPivot_spec {d L b s : ℕ} (hd : 2 ≤ d) (hs : s ≤ L)
    (η : Fin d → ℝ) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (hbin : ∀ i, |η i| ∈ targetMagnitudeBin b (targetRadiusExponent d L) (m i).val)
    (hzero : ∃ i, (m i).val = 0) (j : Fin d)
    (hj : j ∈ (targetScoreOrder (fun i => (m i).val) s).head?) :
    let score i := (m i).val + targetCoordinateNumber i * s
    (∀ i, score j ≤ score i) ∧ (∀ i, score i = score j → j ≤ i) ∧
      ∀ i, |η i| * targetRadix b ^ (targetCoordinateNumber i * s) ≤ targetRadix b ^ score i := by
  obtain ⟨hmin, hleast, _, _, _, _⟩ := targetPrefixScore_spec hd hs m hzero j hj
  refine ⟨hmin, hleast, fun i => ?_⟩
  have hupper : |η i| ≤ targetRadix b ^ (m i).val := (hbin i).2
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right hupper (pow_nonneg (targetRadix_pos b).le _)

/-- At a large gap the schedule advances by the block length in (6.28).
The first score plus the gap is the selected minimum among the other scores. -/
theorem targetBlockLength_spec {d L s : ℕ} (hd : 2 ≤ d) (hs : s ≤ L)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (hzero : ∃ i, (m i).val = 0) (j : Fin d)
    (hj : j ∈ (targetScoreOrder (fun i => (m i).val) s).head?) :
    let score i := (m i).val + targetCoordinateNumber i * s
    let gap := targetScoreGap (fun i => (m i).val) s
    IsLeast (score '' {i | i ≠ j}) (score j + gap) ∧
      (4 * d ≤ gap → targetAdvanceLength d L s gap = min (L - s + 1) (gap / (2 * d))) := by
  obtain ⟨_, _, ⟨i, hi, he⟩, hg, _, _⟩ := targetPrefixScore_spec hd hs m hzero j hj
  exact ⟨⟨⟨i, hi, he⟩, fun _ ⟨q, hq, eq⟩ => eq ▸ hg q hq⟩,
    fun large => ite_eq_right (not_lt_of_ge large)⟩

end Sandwich
