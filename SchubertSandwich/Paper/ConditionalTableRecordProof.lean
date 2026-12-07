import SchubertSandwich.Paper.ConditionalEndpointSpecification
import SchubertSandwich.Paper.ConditionalTableRounding
import SchubertSandwich.Paper.TargetPrefix.ComponentRounding
import SchubertSandwich.Paper.TargetPrefix.Pivot
import SchubertSandwich.Paper.TargetPrefix.Precision

/-! # Selecting the one-bit or endpoint entry of each table block -/

namespace Sandwich

open RelativizedClasses Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- For a block's two requests, the same polynomial, root and prefix oracle suffice. -/
def TargetTableRecordReads {n L : ℕ} (runs : Set ℕ → List Bool → Bool → ℕ → Prop) (space b s : ℕ)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (a : Fin L → Bool)
    (entry : TargetAdvanceRecord) : Prop :=
  let gap := targetScoreGap (fun i => (m i).val) s
  match entry with
  | .bit bit => gap < 4 * d[n] ∧ ∀ r : Fin L, r.val + 1 = s → bit = a r
  | .endpoint polynomial root => 4 * d[n] ≤ gap ∧
      ∃ j ∈ (targetScoreOrder (fun i => (m i).val) s).head?,
        ∀ r : Fin L, s ≤ r.val + 1 → r.val + 1 < s + targetAdvanceLength d[n] L s gap →
          let k := b * targetCoordinateNumber j * (r.val + 1)
          let oracle := endpointPrefixOracle s a
          ∃ first second : Bool,
            runs oracle
              (encodeEndpointBit u v w chart m s polynomial root (.digit (k : ℤ))) first space ∧
            runs oracle
              (encodeEndpointBit u v w chart m s polynomial root (.digit ((k : ℤ) + 1)))
              second space ∧
            (first ^^ second) = a r

/-- Lemma 6.34's per-start choice, using precisely the two requests of its large-gap case. -/
theorem targetTableRecord_exists
    {Program : Type} {runs : Program → Set ℕ → List Bool → Bool → ℕ → Prop}
    (endpoint : ∀ b : Polynomial ℕ, ∃ p, EndpointReadout b (runs p) tableDigitRequest) :
    ∃ k, 1 ≤ k ∧ ∃ (program : Program) (power : ℕ),
    ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell →
      let L := 2 ^ ell
      let b := (targetRadixPolynomialNat k).eval n
      ∀ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
        (chart : TargetChart n) (a : Fin L → Bool) (x : chart.Free → ℝ), x ∈ chart.domain →
        ∀ (η : Fin d[n] → ℝ) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)),
          let τ := encodedTargetRadius b d[n] L
          chart.AdmissibleNormal (chart.map u v w bal) x τ η →
          ‖chart.map u v w bal x - targetFromBits b a‖ ≤ τ →
          (∀ i, |η i| ∈ targetMagnitudeBin b (targetRadiusExponent d[n] L) (m i).val) →
          (∃ i, (m i).val = 0) →
          ∀ s : Fin L, ∃ entry : TargetAdvanceRecord,
            entry.Fits ((n + ell) ^ power) ∧
            TargetTableRecordReads (runs program) ((n + ell) ^ power) b (s.val + 1) u v w chart m a
              entry := by
  classical
  obtain ⟨k, hk, rounding⟩ := conditionalRounding
  obtain ⟨program, power, endpointRead⟩ := endpoint (targetRadixPolynomialNat k)
  refine ⟨k, hk, program, power, ?_⟩
  intro n ell hn hell L b u v w bal chart a x hx η m τ hη hnear hbins hzero s
  let start := s.val + 1
  let gap := targetScoreGap (fun i => (m i).val) start
  by_cases small : gap < 4 * d[n]
  · refine ⟨.bit (a s), trivial, small, ?_⟩
    intro r hr
    exact congrArg a (Fin.ext (Nat.succ.inj hr)).symm
  have large : 4 * d[n] ≤ gap := Nat.le_of_not_gt small
  have hb₄ : 4 ≤ b := (Nat.le_add_left _ _).trans (targetRadixPolynomial_spacingBox k n)
  have hb : 0 < b := by omega
  have hs : start ≤ L := Nat.succ_le_of_lt s.isLt
  have hs₀ : 1 ≤ start := Nat.succ_pos _
  have hd : 2 ≤ d[n] := by nlinarith
  have hL : 2 ≤ L := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hell
  obtain ⟨j, i, rest, horder, _⟩ := firstTwoTargetScores hd (fun i => (m i).val) start
  have hj : j ∈ (targetScoreOrder (fun i => (m i).val) start).head? := by simp [horder]
  have ht := (targetAdmissiblePivotAndGap_spec hn hL hb hs₀ hs u v w bal chart a x hx η m hη hnear
    hbins hzero j hj).2.2.2.2.2.2.2.2
  obtain ⟨polynomial, root, numerator, hp, hr, herror, reads⟩ :=
    endpointRead hn hell (targetRadixPolynomial_spacingBox k n) u v w bal chart a s m hzero
      j hj (targetFromBits b a j) ht
  refine ⟨.endpoint polynomial root, ⟨Nat.size_le.mp hp, Nat.size_le.mp hr⟩, large, j, hj, ?_⟩
  intro r hrs hrt
  let μ := b * d[n] * L + 6
  let scale := b * targetCoordinateNumber j * (r.val + 1)
  have hscale : scale ≤ b * d[n] * L := Nat.mul_le_mul
    (Nat.mul_le_mul_left b (Nat.succ_le_of_lt j.isLt)) (Nat.succ_le_of_lt r.isLt)
  have room : scale + 2 ≤ μ := by dsimp only [μ]; omega
  have hrt' : r.val + 1 < start + min (L - start + 1) (gap / (2 * d[n])) := by
    change r.val + 1 < start + targetAdvanceLength d[n] L start gap at hrt
    simpa only [targetAdvanceLength, ite_eq_right small] using hrt
  have rounded := rounding hn hL hb₄ hs₀ hs (targetRadixPolynomial_spacingWidth k n)
    u v w bal chart a m hzero j hj large ht _ herror r hrs hrt'
  have admissible : tableDigitRequest μ (.digit (scale : ℤ)) := by
    simp only [tableDigitRequest, Int.natCast_nonneg, true_and, Int.ofNat_le]
    omega
  have next : tableDigitRequest μ (.digit ((scale : ℤ) + 1)) := by
    unfold tableDigitRequest
    omega
  exact ⟨_, _, reads _ admissible, reads _ next,
    DyadicBitRequest.roundedParity numerator (μ + 2) scale (by omega) (a r) rounded⟩

end Sandwich
