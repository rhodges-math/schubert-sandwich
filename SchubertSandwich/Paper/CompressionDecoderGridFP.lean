import SchubertSandwich.Paper.CompressionDecoderSlabFP

/-! # Polynomial-time grid decoding

First recover every nonpivot index by a clipped quotient. Their cleared residuals
give the row sum for the pivot quotient. All selected words fit the common width,
including inputs that will later be rejected.
-/

namespace Sandwich

open Complexity Encodings LinearProgramming

attribute [local irreducible] decoderRank decoderAccuracy decoderWorkingWidth decoderBaseBudget
  compressionWire rawCoefficientValue decoderPivot

private theorem decoderSourcePrecision_unary :
    UnaryFn fun z => sourcePrecision (decoderRank z) (decoderAccuracy z) :=
  sourcePrecision_unary decoderRank_unary decoderAccuracy_unary

/-- The target spacing numerator is a polynomial-time binary power of two. -/
theorem decoderGridStep_wordFn : WordFn decoderWorkingWidth decoderGridStep := by
  unfold decoderGridStep
  simpa only [one_mul] using
    (WordFn.const decoderWorkingWidth_unary 1).mul_pow
      (decoderSourcePrecision_unary.add (UnaryFn.const 3))

/-- The first target center is a polynomial-time signed numerator. -/
theorem decoderGridBase_wordFn : WordFn decoderWorkingWidth decoderGridBase := by
  unfold decoderGridBase predicateTargetNum
  let hW := decoderWorkingWidth_unary
  have hp := decoderSourcePrecision_unary
  have ht := targetPrecision_unary decoderRank_unary decoderAccuracy_unary
  have hβ := natClogTwo_unary ((UnaryFn.const 100).mul decoderRank_unary)
  have hleft := ((WordFn.const hW 1).mul_pow (((ht.add hp).add (UnaryFn.const 3)).sub hβ)).neg
  have hright := (WordFn.const hW 1).mul_pow (hp.add (UnaryFn.const 2))
  simpa only [Nat.cast_zero, mul_zero, zero_add, one_mul] using
    hleft.add hright

private theorem decoderOffset_wordFn :
    WordFn (fun y => decoderWorkingWidth (pairFst y)) fun y =>
      (shortSeedOrdinary (decoderRank (pairFst y))
        (sourcePrecision (decoderRank (pairFst y)) (decoderAccuracy (pairFst y)))
        (pairSnd (pairFst y))
        (nonpivotOrdinal (decoderPivot (pairFst y)) (pairSnd y).length) : ℤ) := by
  exact shortSeedOrdinary_wordFn (decoderRank_unary.comp pairFst_mem_FP)
    (decoderSourcePrecision_unary.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    (decoderWorkingWidth_unary.comp pairFst_mem_FP)
    (nonpivotOrdinal_unary (decoderPivot_unary.comp pairFst_mem_FP) UnaryFn.idx)
    (fun y => by
      unfold ordinaryOffsetBits decoderWorkingWidth decoderBaseBudget
      dsimp only
      omega)

private theorem decoderPivotOffset_wordFn :
    WordFn decoderWorkingWidth fun z =>
      (shortSeedPivot (decoderRank z) (sourcePrecision (decoderRank z) (decoderAccuracy z))
        (pairSnd z) : ℤ) :=
  shortSeedPivot_wordFn decoderRank_unary decoderSourcePrecision_unary pairSnd_mem_FP
    decoderWorkingWidth_unary (fun _ => by
      unfold pivotOffsetBits decoderWorkingWidth decoderBaseBudget
      dsimp only
      omega)

/-- Every decoded nonpivot index is computed in polynomial-time binary arithmetic. -/
theorem decoderOrdinaryIndex_wordFn :
    WordFn (fun y => decoderWorkingWidth (pairFst y)) fun y =>
      decoderOrdinaryIndex (pairFst y) (pairSnd y).length := by
  have hnum := (decoderValue_wordFn.sub (decoderSlabRadius_wordFn.comp pairFst_mem_FP)).sub
    (decoderGridBase_wordFn.comp pairFst_mem_FP)
  have hstep := decoderGridStep_wordFn.comp pairFst_mem_FP
  have hceil := gridCeilQuotient_wordFn hnum hstep
    (fun y => decoder_fits (code := pairFst y)
      ((decoderPrimitiveBounds (pairFst y)).ordinaryDividend _) (by omega))
    (fun y => decoder_fits (code := pairFst y) (decoderPrimitiveBounds (pairFst y)).step (by omega))
    (fun y => decoderWorkingWidth_ge_two (pairFst y))
    (fun y => decoder_fits (code := pairFst y) (abs_gridCeilNumerator_le
      ((decoderPrimitiveBounds (pairFst y)).ordinaryDividend _)
      (decoderPrimitiveBounds (pairFst y)).step) (by omega))
  exact hceil.add decoderOffset_wordFn

/-- The homogeneous action of the nonpivot coordinates is a polynomial-time sum. -/
theorem decoderRowRest_wordFn : WordFn decoderWorkingWidth decoderRowRest := by
  have hpivot := decoderPivot_unary.comp pairFst_mem_FP
  have hzero := WordFn.const (decoderWorkingWidth_unary.comp pairFst_mem_FP) 0
  have hpoint := (decoderGridBase_wordFn.comp pairFst_mem_FP).add
    ((decoderGridStep_wordFn.comp pairFst_mem_FP).mul decoderOrdinaryIndex_wordFn)
  have hterm := decoderSlabRow_wordFn.mul (hpoint.sub decoderValue_wordFn)
  exact WordFn.sum decoderWorkingWidth_unary (coordinateDimension_unary decoderRank_unary)
    (WordFn.ite (FPPred.eq UnaryFn.idx hpivot) hzero hterm)

/-- The ordinary offsets and the last pivot quotient give a polynomial-time index query. -/
theorem decoderIndex_wordFn :
    WordFn (fun y => decoderWorkingWidth (pairFst y)) fun y =>
      decoderIndex (pairFst y) (pairSnd y).length := by
  have hrow (y : List Bool) := decoder_fits (code := pairFst y)
    ((decoderPrimitiveBounds (pairFst y)).row (pairSnd y).length) (by omega)
  have hnum := pivotGridNumerator_wordFn (decoderGridBase_wordFn.comp pairFst_mem_FP)
    decoderValue_wordFn decoderSlabRow_wordFn
    (decoderSlabLower_wordFn.comp pairFst_mem_FP) (decoderSlabUpper_wordFn.comp pairFst_mem_FP)
    (decoderRowRest_wordFn.comp pairFst_mem_FP) hrow
  have hden := pivotGridDenominator_wordFn (decoderGridStep_wordFn.comp pairFst_mem_FP)
    decoderSlabRow_wordFn hrow
  have hceil := gridCeilQuotient_wordFn hnum hden
    (fun y => decoder_fits (code := pairFst y)
      ((decoderPrimitiveBounds (pairFst y)).pivotDividend _) (by omega))
    (fun y => decoder_fits (code := pairFst y)
      ((decoderPrimitiveBounds (pairFst y)).pivotDivisor _) (by omega))
    (fun y => decoderWorkingWidth_ge_two (pairFst y))
    (fun y => decoder_fits (code := pairFst y) (abs_gridCeilNumerator_le
      ((decoderPrimitiveBounds (pairFst y)).pivotDividend _)
      ((decoderPrimitiveBounds (pairFst y)).pivotDivisor _)) (by omega))
  exact WordFn.ite (FPPred.eq UnaryFn.idx (decoderPivot_unary.comp pairFst_mem_FP))
    (hceil.add (decoderPivotOffset_wordFn.comp pairFst_mem_FP)) decoderOrdinaryIndex_wordFn

/-- Every decoded grid residual is computed at the uniform signed width. -/
theorem decoderResidual_wordFn :
    WordFn (fun y => decoderWorkingWidth (pairFst y)) fun y =>
      decoderCoordinate (pairFst y) (decoderIndex (pairFst y) (pairSnd y).length) -
        rawCoefficientValue (compressionWire (pairFst y)) (pairSnd y).length :=
  ((decoderGridBase_wordFn.comp pairFst_mem_FP).add
    ((decoderGridStep_wordFn.comp pairFst_mem_FP).mul decoderIndex_wordFn)).sub decoderValue_wordFn

attribute [local irreducible] decoderIndex decoderCoordinate decoderSlabRow decoderRowRest

private theorem decoderPivotRow_wordFn : WordFn decoderWorkingWidth
    (fun z => decoderSlabRow z (decoderPivot z)) :=
  decoderSlabRow_wordFn.atIndex (C := id) id_mem_FP decoderPivot_unary

private theorem decoderPivotResidual_wordFn : WordFn decoderWorkingWidth (fun z =>
    decoderCoordinate z (decoderIndex z (decoderPivot z)) -
      rawCoefficientValue (compressionWire z) (decoderPivot z)) :=
  WordFn.atIndex (W := decoderWorkingWidth) (C := id)
    (f := fun z i => decoderCoordinate z (decoderIndex z i) -
      rawCoefficientValue (compressionWire z) i)
    decoderResidual_wordFn id_mem_FP decoderPivot_unary

/-- The decoded row value includes the single selected pivot term. -/
theorem decoderRowValue_wordFn : WordFn decoderWorkingWidth decoderRowValue := by
  unfold decoderRowValue
  exact decoderRowRest_wordFn.add (decoderPivotRow_wordFn.mul decoderPivotResidual_wordFn)

end Sandwich
