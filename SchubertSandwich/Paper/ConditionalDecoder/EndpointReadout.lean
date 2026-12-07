import SchubertSandwich.Paper.ConditionalDecoder.DyadicRoundingBits
import SchubertSandwich.RelativizedClasses.IndexedRootApproximation

/-! # Bit-addressed readout from one signed dyadic endpoint -/

namespace Sandwich

open RelativizedClasses

private theorem signedMagnitude_eq (z : ℤ) :
    (z : ℝ) = if z < 0 then -(z.natAbs : ℝ) else (z.natAbs : ℝ) := by
  cases z with
  | ofNat n =>
    change (n : ℝ) = if (n : ℤ) < 0 then -(n : ℝ) else (n : ℝ)
    exact (ite_eq_right (not_lt_of_ge (Int.natCast_nonneg n))).symm
  | negSucc n =>
    rw [ite_eq_left (Int.negSucc_lt_zero n)]
    rw [Int.natAbs_negSucc, Int.cast_negSucc]

private theorem scaledDyadic_eq (z : ℤ) {precision scale : ℕ} (hs : scale ≤ precision) :
    let q := precision + 1 - scale
    let absValue := (z.natAbs : ℝ) / (2 : ℝ) ^ (q + 1)
    (2 : ℝ) ^ scale * ((z : ℝ) / (2 : ℝ) ^ (precision + 2)) =
      if z < 0 then -absValue else absValue := by
  dsimp only
  let q := precision + 1 - scale
  have he : precision + 2 = scale + (q + 1) := by unfold q; omega
  have hdiv (x : ℝ) :
      (2 : ℝ) ^ scale * (x / (2 : ℝ) ^ (precision + 2)) =
        x / (2 : ℝ) ^ (q + 1) := by
    rw [he, pow_add]
    field_simp
  rw [hdiv, signedMagnitude_eq]
  split <;> ring

/-- The two output indices recover a digit from the real numerator of its endpoint record. -/
theorem targetEndpoint_twoBits (value : ComplexDyadicNumerators) {precision scale : ℕ}
    (hs : scale ≤ precision) (bit : Bool)
    (h : let y := (2 : ℝ) ^ scale * (value.value precision).re
      |y - (round y : ℝ)| < 1 / 2 ∧ round y % 2 = (if bit then 1 else 0)) :
    let q := precision + 1 - scale
    ((value.bit false (q + 2)) ^^ (value.bit false (q + 1))) = bit := by
  let z := value.1
  let q := precision + 1 - scale
  let x := (z.natAbs : ℝ) / (2 : ℝ) ^ (q + 1)
  let y := (2 : ℝ) ^ scale * (value.value precision).re
  have hy : y = if z < 0 then -x else x := scaledDyadic_eq z hs
  have hstrict : |y - (round y : ℝ)| < 1 / 2 := h.1
  have ht : |(if decide (z < 0) then -x else x) -
      (round (if decide (z < 0) then -x else x) : ℝ)| < 1 / 2 := by
    rw [hy] at hstrict
    simpa only [decide_eq_true_eq] using hstrict
  have hparity := round_signed_dyadic_bit (decide (z < 0)) z.natAbs q ht
  dsimp only at hparity
  change (z.natAbs.testBit (q + 1) ^^ z.natAbs.testBit q) = bit
  apply Bool.eq_iff_iff.mpr
  rw [← hparity]
  have hb : round y % 2 = (if bit then 1 else 0) := h.2
  change round (if decide (z < 0) then -x else x) % 2 = 1 ↔ bit = true
  have hy' : (if decide (z < 0) then -x else x) = y := by
    simpa only [decide_eq_true_eq] using hy.symm
  rw [hy', hb]
  cases bit <;> simp

end Sandwich
