import SchubertSandwich.Paper.TargetPrefix.GapWidth
import SchubertSandwich.Paper.TargetPrefix.Intervals
import SchubertSandwich.Paper.ConditionalTargetRounding

/-! # Reading a block from a sufficiently accurate left endpoint -/

namespace Sandwich

open Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

/-- Lemma 6.30. The same endpoint approximation recovers all digits up to the clipped
block length. The width exponent is uniform for all charts and triples. -/
theorem conditionalRounding :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {n L b s : ℕ}, 2 ≤ n → 2 ≤ L → 4 ≤ b → 1 ≤ s → s ≤ L →
      3 * (d[n] + 1) * 2 ^ (n ^ k) ≤ 2 ^ b →
      ∀ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
        (chart : TargetChart n) (a : Fin L → Bool)
        (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)),
        (∃ i, (m i).val = 0) →
        ∀ j ∈ (targetScoreOrder (fun i => (m i).val) s).head?,
          let gap := targetScoreGap (fun i => (m i).val) s
          let blocklen := min (L - s + 1) (gap / (2 * d[n]))
          let slab := targetPrefixSlab b s a m j
          let J := slab.admissibleProjection chart (chart.map u v w bal)
            (encodedTargetRadius b d[n] L)
          let t := targetFromBits b a j
          let e := sInf (connectedComponentIn J t)
          4 * d[n] ≤ gap → t ∈ J →
          ∀ approximation : ℝ, |approximation - e| ≤ 1 / (2 : ℝ) ^ (b * d[n] * L + 5) →
            ∀ r : Fin L, s ≤ r.val + 1 → r.val + 1 < s + blocklen →
              let value := (2 : ℝ) ^ (b * targetCoordinateNumber j * (r.val + 1)) * approximation
              |value - (round value : ℝ)| < 1 / 2 ∧ round value % 2 = (if a r then 1 else 0) := by
  classical
  obtain ⟨k, hk, width⟩ := targetAdmissibleGapWidth_spec
  refine ⟨k, hk, ?_⟩
  intro n L b s hn hL hb hs hsL hspacing u v w bal chart a m hzero j hj
  dsimp only
  intro hgap ht approximation happrox r hrs hrt
  have hd : 2 ≤ d[n] := by nlinarith
  have hb' : 0 < b := by omega
  obtain ⟨_, _, _, _, hscore, hpivot⟩ := targetPrefixScore_spec hd hsL m hzero j hj
  have valid := targetPrefixSlab_valid b s a m j hpivot
  obtain ⟨e, emax, hEnds, hComp, hWidth⟩ :=
    width hn hL hb' hs hsL u v w bal chart a m j hj hspacing valid ht
  have hm : targetFromBits b a j ∈ Icc e emax := by
    rw [← hComp]
    exact mem_connectedComponentIn ht
  have hErr : |approximation - e| ≤ targetRadix (b * d[n] * L + 5) := by
    rw [hComp, csInf_Icc hEnds, one_div] at happrox
    exact happrox
  have rule := (targetDecodingRule_spec hd hL hb hs hsL (m j).val j a hscore).2 hgap
  rw [← rule.1] at hrt
  exact (rule.2.2 r hrs hrt).2.2.2.2 e approximation hm.1
    ((sub_le_sub_right hm.2 e).trans hWidth) hErr

end Sandwich
