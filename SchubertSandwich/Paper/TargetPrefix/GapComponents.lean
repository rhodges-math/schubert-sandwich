import SchubertSandwich.Paper.ConditionalBox.BoxComponentBounds
import SchubertSandwich.Paper.TargetPrefix.GapArithmetic

/-! # The gap estimate from the uniform component bound -/

noncomputable section
namespace Sandwich

open CompactIncidence Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

/-- One exponent supplies the precision margin for the gap estimate at every
prefix and for every selected box or face. -/
def TargetAdmissibleGapWidth : Prop := by
  classical
  exact ∃ k : ℕ, 1 ≤ k ∧
    ∀ {n L b s : ℕ}, 2 ≤ n → 2 ≤ L → 0 < b → 1 ≤ s → s ≤ L →
    ∀ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
      (c : TargetChart n) (a : Fin L → Bool)
      (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (j : Fin d[n]),
      j ∈ (targetScoreOrder (fun i => (m i).val) s).head? →
      3 * (d[n] + 1) * 2 ^ (n ^ k) ≤ 2 ^ b →
      let τ := encodedTargetRadius b d[n] L
      let t : Fin d[n] → ℝ := targetFromBits b a
      let box := targetPrefixSlab b s a m j
      let J := box.admissibleProjection c (c.map u v w bal) τ
      let g := targetScoreGap (fun i => (m i).val) s
      box.Valid → t j ∈ J →
      ∃ p q : ℝ, p ≤ q ∧ connectedComponentIn J (t j) = Icc p q ∧
        q - p ≤ targetGapWidth b (targetRadiusExponent d[n] L) (m j).val
          (targetCoordinateNumber j) s g

/-- Applying (6.16) to the component containing the pivot coordinate gives
(6.29) with the same uniform exponent. -/
theorem targetAdmissibleGap_of_components (hComponents : TargetAdmissibleBoxComponents) :
    TargetAdmissibleGapWidth := by
  classical
  obtain ⟨k, hk, bound⟩ := hComponents
  refine ⟨k, hk, ?_⟩
  intro n L b s hn hL hb hs hsL u v w bal c a m j hj hprec
  dsimp only
  intro hbox ht
  have hτ : 0 < encodedTargetRadius b d[n] L := pow_pos (targetRadix_pos _) _
  have hmj : (m j).val < targetRadiusExponent d[n] L := by
    by_contra h
    have hpos := hbox.2
    change 0 < if (m j).val < targetRadiusExponent d[n] L
      then targetRadix b ^ ((m j).val + 1) else 0 at hpos
    rw [ite_eq_right h] at hpos
    exact (lt_irrefl 0) hpos
  have hwidth := (bound hn u v w bal c _ hbox hτ).2 _ ht
  exact targetAdmissibleGapEstimate_spec (k := k) hn hL hb hs hsL u v w bal c a m j
    hj hprec hmj hwidth

end Sandwich
