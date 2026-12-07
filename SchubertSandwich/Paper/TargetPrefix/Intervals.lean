import SchubertSandwich.Paper.TargetPrefix.NormalBins
import SchubertSandwich.Paper.ConditionalTargetScores
import SchubertSandwich.Paper.ConditionalTargetTails

/-! # The pivot scores and the compact intervals of a prefix -/

noncomputable section
namespace Sandwich

open Set

/-- The first score, with least-index tie-breaking, has a positive bin lower
bound. The second score gives the shared gap bound for all other coordinates. -/
theorem targetPrefixScore_spec {d L s : ℕ} (hd : 2 ≤ d) (hsL : s ≤ L)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (hzero : ∃ i, (m i).val = 0)
    (j : Fin d) (hj : j ∈ (targetScoreOrder (fun i => (m i).val) s).head?) :
    let m' : Fin d → ℕ := fun i => (m i).val
    let g := targetScoreGap m' s
    (∀ i, targetScore m' s j ≤ targetScore m' s i) ∧
    (∀ i, targetScore m' s i = targetScore m' s j → j ≤ i) ∧
    (∃ i ≠ j, targetScore m' s i = targetScore m' s j + g) ∧
    (∀ i ≠ j, targetScore m' s j + g ≤ targetScore m' s i) ∧
    targetScore m' s j ≤ d * L ∧ (m j).val < targetRadiusExponent d L := by
  let m' : Fin d → ℕ := fun i => (m i).val
  obtain ⟨j', i, rest, hsorted, hij, hfirst, hleast, hsecond, hgap⟩ :=
    firstTwoTargetScores hd m' s
  change j ∈ (targetScoreOrder m' s).head? at hj
  rw [hsorted] at hj
  have hj' : j' = j := by simpa using hj
  subst j'
  have hle (k : Fin d) : targetCoordinateNumber k * s ≤ d * L :=
    Nat.mul_le_mul (Nat.succ_le_of_lt k.isLt) hsL
  have hmin : targetScore m' s j ≤ d * L := by
    obtain ⟨k, hk⟩ := hzero
    have h := hfirst k
    unfold targetScore at h
    change m' k = 0 at hk
    rw [hk, zero_add] at h
    exact h.trans (hle k)
  have hK : d * L < targetRadiusExponent d L := by
    unfold targetRadiusExponent
    nlinarith
  have hmj : m' j < targetRadiusExponent d L :=
    ((Nat.le_add_right _ _).trans hmin).trans_lt hK
  exact ⟨hfirst, hleast, ⟨i, hij.symm, hsecond⟩, hgap, hmin, hmj⟩

/-- A prefix slab whose pivot precedes the last bin has valid interval data. -/
theorem targetPrefixSlab_valid {d L : ℕ} (b s : ℕ) (a : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (j : Fin d)
    (hmj : (m j).val < targetRadiusExponent d L) :
    (targetPrefixSlab b s a m j).Valid := by
  have hρ : 0 < targetRadix b := targetRadix_pos _
  have hρ' : targetRadix b ≤ 1 := by
    simpa [targetRadix] using targetRadix_antitone b.zero_le
  refine ⟨fun i => ?_, ?_⟩
  · dsimp only [targetPrefixSlab]
    refine ⟨by positivity, ?_, ?_, pow_le_one₀ hρ.le hρ'⟩
    · split <;> positivity
    · split
      · exact pow_le_pow_of_le_one hρ.le hρ' (by omega)
      · positivity
  · dsimp only [targetPrefixSlab]
    rw [ite_eq_left hmj]
    positivity

/-- Proximity to the complete target controls every nonpivot prefix interval
by the sum of the unknown tail and the perturbation tolerance. -/
theorem targetPrefixSlab_coord_mem {d L b s : ℕ} (hb : 0 < b) (hs : 1 ≤ s) (hsL : s ≤ L)
    (a : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (j i : Fin d)
    (y : Fin d → ℝ) (hy : ‖y - targetFromBits b a‖ ≤ encodedTargetRadius b d L) :
    let box := targetPrefixSlab b s a m j
    y i ∈ Icc (box.center i - box.halfWidth i) (box.center i + box.halfWidth i) := by
  let ρ := targetRadix b
  let K := targetRadiusExponent d L
  let τ := encodedTargetRadius b d L
  let t : Fin d → ℝ := targetFromBits b a
  let box := targetPrefixSlab b s a m j
  have hρ : 0 < ρ := targetRadix_pos _
  have hρ' : ρ ≤ 1 := by simpa [ρ, targetRadix] using targetRadix_antitone b.zero_le
  have hτ : 0 < τ := pow_pos hρ _
  have hsup : |y i - t i| ≤ τ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg hτ.le).mp hy i
  have hexp : targetCoordinateNumber i * s ≤ K := by
    apply (Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) hsL).trans
    unfold K targetRadiusExponent
    nlinarith
  have hsmall : τ ≤ ρ ^ (targetCoordinateNumber i * s) :=
    pow_le_pow_of_le_one hρ.le hρ' hexp
  have htail := targetPrefix_tail_le hb hs a i
  have hdiff : y i - box.center i = (y i - t i) + (t i - box.center i) := by ring
  have habs : |y i - box.center i| ≤ box.halfWidth i := by
    rw [hdiff]
    apply (abs_add_le _ _).trans
    have htail₀ : 0 ≤ t i - box.center i := htail.1
    have htail' : t i - box.center i ≤ 2 * ρ ^ (targetCoordinateNumber i * s) := htail.2
    rw [abs_of_nonneg htail₀]
    have hle := add_le_add (hsup.trans hsmall) htail'
    change _ ≤ 3 * ρ ^ (targetCoordinateNumber i * s)
    linarith
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

end Sandwich
