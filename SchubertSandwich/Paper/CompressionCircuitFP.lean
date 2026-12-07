import SchubertSandwich.Paper.CompressionDecoderGridFP
import SchubertSandwich.Paper.CompressionLastFP
import SchubertSandwich.Encodings.WordWidths

/-! # Polynomial-time validity and output of the seed decoder

The final test checks the input length, the grid ranges, and the ambient and slab
inequalities. Valid output words are truncated to the prescribed target field width.
-/

namespace Sandwich

open Complexity Encodings LinearProgramming

attribute [local irreducible] decoderRank decoderAccuracy decoderWorkingWidth decoderIndex
  decoderCoordinate rawCoefficientValue decoderPivot decoderSlabRow decoderRowValue

private theorem decoderIndices_fpPred : FPPred fun z =>
    ∀ i < coordinateDimension (decoderRank z), 0 ≤ decoderIndex z i ∧
      decoderIndex z i < (2 : ℤ) ^ targetCoordinateBits (decoderRank z) (decoderAccuracy z) ∧
      decoderIndex z i ≤ decoderLastIndex z i ∧
      (i = decoderPivot z ∨
        |decoderCoordinate z (decoderIndex z i) - rawCoefficientValue (compressionWire z) i| ≤
          decoderSlabRadius z) := by
  let hW := decoderWorkingWidth_unary.comp pairFst_mem_FP
  have hcap : WordFn (fun y => decoderWorkingWidth (pairFst y)) fun y =>
      (2 : ℤ) ^ targetCoordinateBits (decoderRank (pairFst y)) (decoderAccuracy (pairFst y)) := by
    simpa only [one_mul] using
      (WordFn.const hW 1).mul_pow (decoderTargetBits_unary.comp pairFst_mem_FP)
  have hindex (y : List Bool) :=
    (decoderPrimitiveBounds (pairFst y)).index (pairSnd y).length
  have hcapBound (y : List Bool) :
      |(2 : ℤ) ^ targetCoordinateBits (decoderRank (pairFst y)) (decoderAccuracy (pairFst y))| ≤
        (2 : ℤ) ^ decoderBaseBudget (pairFst y) := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (decoderTargetBits_bound (pairFst y))
  have hnonnegative := (FPPred.neg_of_wordFn decoderIndex_wordFn
    (fun y => decoder_fits (hindex y) (by omega))).not.of_iff (fun _ => not_lt)
  have hbounded := FPPred.lt_of_wordFn decoderIndex_wordFn hcap fun y =>
    decoder_fits (abs_sub_le_two_pow (hindex y) (hcapBound y)) (by omega)
  have hlast := FPPred.le_of_wordFn decoderIndex_wordFn decoderLastIndex_wordFn fun y =>
    decoder_fits (abs_sub_le_two_pow (hindex y)
      (decoderLastIndex_abs_le (pairFst y) (pairSnd y).length)) (by omega)
  have hres (y : List Bool) :=
    (decoderPrimitiveBounds (pairFst y)).finalResidual (pairSnd y).length
  have hresidual := decoderResidual_wordFn.abs (fun y => decoder_fits (hres y) (by omega))
  have hbox := FPPred.le_of_wordFn hresidual (decoderSlabRadius_wordFn.comp pairFst_mem_FP) fun y =>
    decoder_fits (abs_sub_le_two_pow (abs_abs_le_two_pow (hres y))
      (decoderPrimitiveBounds (pairFst y)).radius) (by omega)
  have hpivot := FPPred.eq UnaryFn.idx (decoderPivot_unary.comp pairFst_mem_FP)
  exact (FPPred.forall_lt (coordinateDimension_unary decoderRank_unary)
    (hnonnegative.and (hbounded.and (hlast.and (hpivot.or hbox))))).of_iff fun _ => by
      simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem decoderSlot_fpPred :
    FPPred fun z =>
      slotOfWitnessBits (decoderRank z) (decoderAccuracy z)
        (shortSeedWitness (decoderRank z) (sourcePrecision (decoderRank z) (decoderAccuracy z))
          (pairSnd z)) < coefficientCap (decoderRank z) := by
  let n := decoderRank
  let s := decoderAccuracy
  let p := fun z => sourcePrecision (n z) (s z)
  let witness := fun z => shortSeedWitness (n z) (p z) (pairSnd z)
  let W := fun z => slotBits (n z) + slotBits (n z) + 3
  have hp := sourcePrecision_unary decoderRank_unary decoderAccuracy_unary
  have hB := slotBits_unary decoderRank_unary
  have hW : UnaryFn W := (hB.add hB).add (UnaryFn.const 3)
  have hfields := drop_mem_FP (shortSeedWitness_mem_FP decoderRank_unary hp pairSnd_mem_FP)
    ((coordinateDimension_unary decoderRank_unary).mul hp)
  have hslot := fixedFieldValue_wordFn hB hW (UnaryFn.const 0) hfields
    (fun z => by change slotBits (n z) ≤ slotBits (n z) + slotBits (n z) + 3; omega)
  have hcap := coefficientCap_wordFn decoderRank_unary hW
  refine (FPPred.lt_of_wordFn hslot hcap fun z => ?_).of_iff fun _ => by
    constructor <;> intro h <;> exact_mod_cast h
  apply fits_of_abs_le_two_pow (E := slotBits (n z) + slotBits (n z) + 1) _
    (by dsimp only [W]; omega)
  apply abs_sub_le_two_pow
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (fixedFieldValue_lt (slotBits (n z))
      ((witness z).drop (coordinateDimension (n z) * p z)) 0).le
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast coefficientCap_le_two_pow_slotBits (n z)

/-- All checks on a proposed compressed seed are polynomial-time. -/
theorem validShortSeed_fpPred : FPPred ValidShortSeed := by
  have hrank := FPPred.le (UnaryFn.const 2) decoderRank_unary
  have hinput := nontrivialCode_fpPred.comp compressionData_mem_FP
  have hsame := FPPred.eq (inputRank_unary.comp compressionData_mem_FP) decoderRank_unary
  have hp := sourcePrecision_unary decoderRank_unary decoderAccuracy_unary
  have hlength := FPPred.le (shortSeedBits_unary decoderRank_unary hp)
    (UnaryFn.length pairSnd_mem_FP)
  have hsmall := FPPred.eq decoderSlabCase_unary (UnaryFn.const 1)
  have hstored := shortSeedRow_clipped_unary decoderRank_unary hp pairSnd_mem_FP
  have hzero := FPPred.eq hstored (UnaryFn.const 0)
  have hsign := FPPred.of_flag (shortSeedSign_mem_FP decoderRank_unary hp pairSnd_mem_FP)
  have hfalse : FPPred fun z => shortSeedSign (decoderRank z)
      (sourcePrecision (decoderRank z) (decoderAccuracy z)) (pairSnd z) = false := by
    apply hsign.not.of_iff
    intro z
    cases shortSeedSign (decoderRank z)
      (sourcePrecision (decoderRank z) (decoderAccuracy z)) (pairSnd z) <;> simp
  have hunused := hsmall.or (hzero.and hfalse)
  have hrow := FPPred.lt compressionRow_unary (coordinateDimension_unary decoderRank_unary)
  have hpivotWord : WordFn decoderWorkingWidth (fun z => decoderSlabRow z (decoderPivot z)) :=
    decoderSlabRow_wordFn.atIndex (C := id) id_mem_FP decoderPivot_unary
  have hpivot := (FPPred.eq_of_wordFn hpivotWord (WordFn.const decoderWorkingWidth_unary 0)
    (fun z => by
      simpa only [sub_zero] using decoder_fits (code := z)
        ((decoderPrimitiveBounds z).row (decoderPivot z)) (by omega))).not
  have hlo := FPPred.le_of_wordFn decoderSlabLower_wordFn decoderRowValue_wordFn fun z =>
    decoder_fits (abs_sub_le_two_pow (decoderPrimitiveBounds z).lower
      (decoderPrimitiveBounds z).rowValue) (by omega)
  have hhi := FPPred.le_of_wordFn decoderRowValue_wordFn decoderSlabUpper_wordFn fun z =>
    decoder_fits (abs_sub_le_two_pow (decoderPrimitiveBounds z).rowValue
      (decoderPrimitiveBounds z).upper) (by omega)
  exact hrank.and (hinput.and (hsame.and (hlength.and (hunused.and
    (hrow.and (hpivot.and (decoderIndices_fpPred.and (hlo.and (hhi.and decoderSlot_fpPred)))))))))

/-- The full rank-uniform seed-and-witness decoder runs in polynomial time. -/
theorem discrepancyDecoder_mem_FP : discrepancyDecoder ∈ FP := by
  classical
  let W := fun z => targetCoordinateBits (decoderRank z) (decoderAccuracy z)
  have hnarrow : WordFn (fun y => W (pairFst y))
      (fun y => decoderIndex (pairFst y) (pairSnd y).length) :=
    decoderIndex_wordFn.narrow (decoderTargetBits_unary.comp pairFst_mem_FP)
      (fun y => (decoderTargetBits_bound (pairFst y)).trans (by
        unfold decoderWorkingWidth
        omega))
  have hdecode := vecStr_mem_FP (W := W) (f := decoderIndex)
    (coordinateDimension_unary decoderRank_unary) hnarrow
  have hwitness := shortSeedWitness_mem_FP decoderRank_unary
    (sourcePrecision_unary decoderRank_unary decoderAccuracy_unary) pairSnd_mem_FP
  have hsuccess := mem_FP_pair hdecode hwitness
  have hfallback := mem_FP_pair
    ((seedLength_unary decoderRank_unary decoderAccuracy_unary).replicate_mem_FP false)
    ((witnessLength_unary decoderRank_unary decoderAccuracy_unary).replicate_mem_FP false)
  unfold discrepancyDecoder
  exact validShortSeed_fpPred.ite_mem_FP hsuccess hfallback

/-- The accuracy-one seed circuit is a polynomial-time projection of the uniform decoder. -/
theorem compressionCircuit_mem_FP : compressionCircuit ∈ FP := by
  classical
  have hcontext := mem_FP_comp pairFst_mem_FP compressionContext_mem_FP
  have hcall := descriptionCode_mem_FP (inputRank_unary.comp hcontext)
    (UnaryFn.const 1) pairSnd_mem_FP
  have hseed := mem_FP_comp (mem_FP_comp hcall discrepancyDecoder_mem_FP) pairFst_mem_FP
  have hlen := (compressionArity_unary.comp pairFst_mem_FP).add (UnaryFn.const 1)
  unfold compressionCircuit seedMap
  exact (nontrivialCode_fpPred.comp hcontext).ite_mem_FP hseed (hlen.replicate_mem_FP false)

end Sandwich
