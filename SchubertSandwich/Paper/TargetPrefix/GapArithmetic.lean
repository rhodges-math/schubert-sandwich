import SchubertSandwich.Paper.ConditionalBox.SlabIntervals
import SchubertSandwich.Paper.ConditionalTargetGapWidth

/-! # The gap bound for the component in a signed box or face -/

noncomputable section
namespace Sandwich

open CompactIncidence Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

/-- The geometric component bound with exponent `n ^ k` yields (6.29) for
the component containing the coordinate currently being decoded. -/
theorem targetAdmissibleGapEstimate_spec {n L b s k : ℕ}
    (hn : 2 ≤ n) (hL : 2 ≤ L) (hb : 0 < b) (hs : 1 ≤ s) (hsL : s ≤ L)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (c : TargetChart n) [DecidableEq c.Free] (a : Fin L → Bool)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (j : Fin d[n])
    (hj : j ∈ (targetScoreOrder (fun i => (m i).val) s).head?)
    (hprec : 3 * (d[n] + 1) * 2 ^ (n ^ k) ≤ 2 ^ b)
    (hmj : (m j).val < targetRadiusExponent d[n] L) :
    let τ := encodedTargetRadius b d[n] L
    let t : Fin d[n] → ℝ := targetFromBits b a
    let box := targetPrefixSlab b s a m j
    let J := box.admissibleProjection c (c.map u v w bal) τ
    let g := targetScoreGap (fun i => (m i).val) s
    (∃ p q : ℝ, p ≤ q ∧ connectedComponentIn J (t j) = Icc p q ∧
      q - p ≤ box.widthBound ((2 : ℕ) ^ (n ^ k) : ℕ) τ) →
    ∃ p q : ℝ, p ≤ q ∧ connectedComponentIn J (t j) = Icc p q ∧
      q - p ≤ targetGapWidth b (targetRadiusExponent d[n] L) (m j).val
        (targetCoordinateNumber j) s g := by
  dsimp only
  rintro ⟨p, q, hpq, hcomponent, hwidth⟩
  exact ⟨p, q, hpq, hcomponent,
    targetGapEstimate_spec hn hL hb hs hsL a m j hj (2 ^ (n ^ k)) hprec hmj p q hwidth⟩

end Sandwich
