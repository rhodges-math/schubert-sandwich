import SchubertSandwich.Paper.CompressionDecoderGridFP

/-! # Computing the last grid index of each interval

The ordinary upper endpoint adds the box radius. The pivot endpoint uses the
opposite end of the cleared row interval with the same denominator.
-/

namespace Sandwich

open Complexity LinearProgramming

attribute [local irreducible] decoderRank decoderAccuracy decoderWorkingWidth decoderBaseBudget
  compressionWire rawCoefficientValue decoderSlabRow decoderRowRest decoderPivot
  decoderGridBase decoderGridStep decoderSlabRadius decoderSlabLower decoderSlabUpper

private theorem decoder_last_cap_bound (code : List Bool) :
    |(2 : ℤ) ^ targetCoordinateBits (decoderRank code) (decoderAccuracy code) - 1| ≤
      (2 : ℤ) ^ decoderBaseBudget code := by
  have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ targetCoordinateBits (decoderRank code) (decoderAccuracy code) :=
    one_le_pow₀ (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr hpow)]
  exact (sub_le_self _ (by norm_num)).trans
    (pow_le_pow_right₀ (by norm_num) (decoderTargetBits_bound code))

private theorem ordinary_last_dividend_bound (code : List Bool) (i : ℕ) :
    |rawCoefficientValue (compressionWire code) i + decoderSlabRadius code -
      decoderGridBase code| ≤ (2 : ℤ) ^ (14 * decoderBaseBudget code + 10) := by
  let e := decoderBaseBudget code
  have h := decoderPrimitiveBounds code
  exact (abs_sub_le_two_pow (abs_add_le_two_pow (h.value i) h.radius) h.base).trans
    (pow_le_pow_right₀ (by norm_num) (show e + e + 1 + e + 1 ≤ 14 * e + 10 by omega))

private theorem pivot_last_dividend_bound (code : List Bool) (i : ℕ) :
    |pivotGridNumerator (decoderGridBase code) (rawCoefficientValue (compressionWire code) i)
      (decoderSlabRow code i) (decoderSlabUpper code) (decoderSlabLower code)
      (decoderRowRest code)| ≤ (2 : ℤ) ^ (14 * decoderBaseBudget code + 10) := by
  have h := decoderPrimitiveBounds code
  have hb := abs_pivotGridNumerator_le h.base (h.value i) (h.row i) h.upper h.lower h.rowRest
  exact hb.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Every last grid index fits the common decoder magnitude budget. -/
theorem decoderLastIndex_abs_le (code : List Bool) (i : ℕ) :
    |decoderLastIndex code i| ≤ (2 : ℤ) ^ (15 * decoderBaseBudget code + 12) := by
  have he : 14 * decoderBaseBudget code + 10 + decoderBaseBudget code + 2 ≤
      15 * decoderBaseBudget code + 12 := by omega
  unfold decoderLastIndex
  split_ifs
  · exact (abs_gridLastQuotient_le (pivot_last_dividend_bound code i)
      (decoder_last_cap_bound code)).trans (pow_le_pow_right₀ (by norm_num) he)
  · exact (abs_gridLastQuotient_le (ordinary_last_dividend_bound code i)
      (decoder_last_cap_bound code)).trans (pow_le_pow_right₀ (by norm_num) he)

private theorem decoder_last_quotient_wordFn {a b : List Bool → ℤ}
    (ha : WordFn (fun y => decoderWorkingWidth (pairFst y)) a)
    (hb : WordFn (fun y => decoderWorkingWidth (pairFst y)) b)
    (han : ∀ y, |a y| ≤ (2 : ℤ) ^ (14 * decoderBaseBudget (pairFst y) + 10))
    (hbd : ∀ y, |b y| ≤ (2 : ℤ) ^ (2 * decoderBaseBudget (pairFst y))) :
    WordFn (fun y => decoderWorkingWidth (pairFst y)) (fun y =>
      let code := pairFst y
      gridLastQuotient (a y) (b y)
        ((2 : ℤ) ^ targetCoordinateBits (decoderRank code) (decoderAccuracy code) - 1)) := by
  have hwidth := decoderWorkingWidth_unary
  have hcap : WordFn decoderWorkingWidth (fun code =>
      (2 : ℤ) ^ targetCoordinateBits (decoderRank code) (decoderAccuracy code) - 1) := by
    simpa only [one_mul] using ((WordFn.const hwidth 1).mul_pow decoderTargetBits_unary).sub
      (WordFn.const hwidth 1)
  refine gridLastQuotient_wordFn ha hb (hcap.comp pairFst_mem_FP)
    (fun y => decoder_fits (code := pairFst y) (han y) (by omega))
    (fun y => decoder_fits (code := pairFst y) (hbd y) (by omega))
    (fun y => decoderWorkingWidth_ge_two (pairFst y)) ?_
  intro y
  have hquot := (abs_tdiv_le_abs (a y) (b y)).trans (han y)
  exact decoder_fits (code := pairFst y)
    (abs_sub_le_two_pow hquot (decoder_last_cap_bound (pairFst y))) (by omega)

/-- Both closed upper endpoints are computed by bounded polynomial-time floor division. -/
theorem decoderLastIndex_wordFn :
    WordFn (fun y => decoderWorkingWidth (pairFst y))
      (fun y => decoderLastIndex (pairFst y) (pairSnd y).length) := by
  have hrow (y : List Bool) := decoder_fits (code := pairFst y)
    ((decoderPrimitiveBounds (pairFst y)).row (pairSnd y).length) (by omega)
  have hpivotNum := pivotGridNumerator_wordFn (decoderGridBase_wordFn.comp pairFst_mem_FP)
    decoderValue_wordFn decoderSlabRow_wordFn
    (decoderSlabUpper_wordFn.comp pairFst_mem_FP) (decoderSlabLower_wordFn.comp pairFst_mem_FP)
    (decoderRowRest_wordFn.comp pairFst_mem_FP) hrow
  have hpivotDen := pivotGridDenominator_wordFn (decoderGridStep_wordFn.comp pairFst_mem_FP)
    decoderSlabRow_wordFn hrow
  have hpivot := decoder_last_quotient_wordFn hpivotNum hpivotDen
    (fun y => pivot_last_dividend_bound (pairFst y) (pairSnd y).length)
    (fun y => (decoderPrimitiveBounds (pairFst y)).pivotDivisor (pairSnd y).length)
  have hordinaryNum := (decoderValue_wordFn.add (decoderSlabRadius_wordFn.comp pairFst_mem_FP)).sub
    (decoderGridBase_wordFn.comp pairFst_mem_FP)
  have hordinary := decoder_last_quotient_wordFn hordinaryNum
    (decoderGridStep_wordFn.comp pairFst_mem_FP)
    (fun y => ordinary_last_dividend_bound (pairFst y) (pairSnd y).length)
    (fun y => (decoderPrimitiveBounds (pairFst y)).step.trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  unfold decoderLastIndex
  exact WordFn.ite (FPPred.eq UnaryFn.idx (decoderPivot_unary.comp pairFst_mem_FP)) hpivot hordinary

end Sandwich
