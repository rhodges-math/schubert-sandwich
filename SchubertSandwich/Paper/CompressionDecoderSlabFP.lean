import SchubertSandwich.Paper.CompressionDecoderBudget
import SchubertSandwich.Paper.CompressionSlabFP

/-! # Polynomial-time slab fields for decoding

The decoder evaluates one coefficient matrix and uses the cleared inverse and normal programs.
All fields are written at the decoder's uniform signed working width.
-/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming

attribute [local irreducible] decoderRank decoderAccuracy decoderWorkingWidth decoderSlabBudget
  compressionWire rawCoefficientMatrix rawCoefficientValue

/-- The working coefficient matrix, in row-major order at the decoder width. -/
private def decoderMatrixWords (code : List Bool) : List Bool :=
  matStr (decoderWorkingWidth code) (rawCoefficientMatrix (compressionWire code))
    (coordinateDimension (decoderRank code)) (coordinateDimension (decoderRank code))

private theorem decoderMatrixWords_mem_FP : decoderMatrixWords ∈ FP := by
  have hd := coordinateDimension_unary decoderRank_unary
  exact matStr_mem_FP hd hd
    (rawCoefficientMatrix_wordFn (mem_FP_comp pairFst_mem_FP compressionWire_mem_FP)
      (decoderWorkingWidth_unary.comp pairFst_mem_FP)
      (UnaryFn.idx.div (hd.comp pairFst_mem_FP)) (UnaryFn.idx.mod (hd.comp pairFst_mem_FP))
      (fun z => (rawPredicateWidth_ge_working _).trans (decoderWorkingWidth_ge_raw (pairFst z))))

private theorem decoderMatrixWords_eq (z : List Bool) :
    decoderMatrixWords z = matStr (decoderWorkingWidth z) (rawCoefficientMatrix (compressionWire z))
      (coordinateDimension (decoderRank z)) (coordinateDimension (decoderRank z)) := rfl

attribute [local irreducible] decoderMatrixWords

/-- The decoder's affine value at its unary coordinate query is polynomial-time. -/
theorem decoderValue_wordFn :
    WordFn (fun y => decoderWorkingWidth (pairFst y)) fun y =>
      rawCoefficientValue (compressionWire (pairFst y)) (pairSnd y).length :=
  rawCoefficientValue_wordFn (mem_FP_comp pairFst_mem_FP compressionWire_mem_FP)
    (decoderWorkingWidth_unary.comp pairFst_mem_FP) UnaryFn.idx
    (fun z => (rawPredicateWidth_ge_working _).trans (decoderWorkingWidth_ge_raw (pairFst z)))

private theorem decoderDenominator_wordFn : WordFn decoderWorkingWidth decoderDenominator :=
  predicateDenominator_wordFn decoderRank_unary decoderAccuracy_unary decoderWorkingWidth_unary

private theorem decoderRadiusNum_wordFn : WordFn decoderWorkingWidth decoderRadiusNum :=
  predicateRadiusNum_wordFn decoderRank_unary decoderAccuracy_unary decoderWorkingWidth_unary

private theorem decoderErrorNum_wordFn : WordFn decoderWorkingWidth decoderErrorNum :=
  predicateErrorNum_wordFn decoderRank_unary decoderAccuracy_unary decoderWorkingWidth_unary

private theorem decoderDenominator_bound (code : List Bool) :
    |decoderDenominator code| ≤ (2 : ℤ) ^ decoderSlabBudget code :=
  decoderSlabScalar_bound code _ le_rfl

/-- The cleared Good and inverse-size comparisons compute the slab case in polynomial time. -/
theorem decoderSlabCase_unary : UnaryFn decoderSlabCase := by
  exact compressionSlabCase_unary (A := decoderSlabBudget) decoderWorkingWidth_unary
    (coordinateDimension_unary decoderRank_unary) decoderDenominator_wordFn decoderRadiusNum_wordFn
    (predicateGoodNum_wordFn decoderRank_unary decoderAccuracy_unary decoderWorkingWidth_unary)
    decoderDenominator_bound
    (fun z => decoderSlabScalar_bound z _ (predicateRadiusNum_le_denominator _ _))
    (fun z => decoderSlabScalar_bound z _ (predicateGoodNum_le_denominator _ _))
    decoderMatrixWords_mem_FP decoderMatrixWords_eq
    (fun z i _ j _ => decoderSlabMatrix_bound z i j) decoderWorkingWidth_ge_slab

/-- The decoder reads only the small-case row and recomputes the large-case maximum. -/
theorem compressionRow_unary : UnaryFn compressionRow := by
  have hmax := compressionInverseRowArgmax_unary (A := decoderSlabBudget)
    decoderWorkingWidth_unary (coordinateDimension_unary decoderRank_unary)
    decoderDenominator_wordFn decoderDenominator_bound decoderMatrixWords_mem_FP
    decoderMatrixWords_eq (fun z i _ j _ => decoderSlabMatrix_bound z i j)
    decoderWorkingWidth_ge_slab
  exact UnaryFn.ite (FPPred.eq decoderSlabCase_unary (UnaryFn.const 1))
    (shortSeedRow_clipped_unary decoderRank_unary
      (sourcePrecision_unary decoderRank_unary decoderAccuracy_unary) pairSnd_mem_FP)
    (UnaryFn.ite (FPPred.eq decoderSlabCase_unary (UnaryFn.const 2)) hmax (UnaryFn.const 0))

/-- The decoder reads a sign bit only in the small-good case. -/
theorem compressionSign_mem_FP : (fun z => [compressionSign z]) ∈ FP := by
  have h := (FPPred.eq decoderSlabCase_unary (UnaryFn.const 1)).ite_mem_FP
    (shortSeedSign_mem_FP decoderRank_unary
      (sourcePrecision_unary decoderRank_unary decoderAccuracy_unary) pairSnd_mem_FP)
    (constFn_mem_FP [false])
  exact mem_FP_of_eq h fun z => by
    unfold compressionSign
    split_ifs <;> rfl

private theorem decoderSlabSign_fpPred : FPPred fun z => compressionSign z = true :=
  FPPred.of_flag compressionSign_mem_FP

/-- The least maximal absolute row index is found in polynomial time. -/
theorem decoderPivot_unary : UnaryFn decoderPivot :=
  compressionSlabPivot_unary (A := decoderSlabBudget) decoderWorkingWidth_unary
    (coordinateDimension_unary decoderRank_unary) decoderSlabCase_unary compressionRow_unary
    decoderSlabSign_fpPred decoderDenominator_wordFn decoderDenominator_bound
    decoderMatrixWords_mem_FP decoderMatrixWords_eq
    (fun z i _ j _ => decoderSlabMatrix_bound z i j) decoderWorkingWidth_ge_slab

/-- Each entry of the decoded homogeneous slab row is computed in polynomial time. -/
theorem decoderSlabRow_wordFn :
    WordFn (fun y => decoderWorkingWidth (pairFst y)) fun y =>
      decoderSlabRow (pairFst y) (pairSnd y).length := by
  unfold decoderSlabRow
  have hX : (fun y => decoderMatrixWords (pairFst y)) ∈ FP :=
    mem_FP_comp (f := pairFst) (g := decoderMatrixWords) pairFst_mem_FP decoderMatrixWords_mem_FP
  exact compressionSlabRow_wordFn
    (A := fun y => decoderSlabBudget (pairFst y))
    (B := fun y => rawCoefficientMatrix (compressionWire (pairFst y)))
    (X := fun y => decoderMatrixWords (pairFst y))
    (decoderWorkingWidth_unary.comp pairFst_mem_FP)
    ((coordinateDimension_unary decoderRank_unary).comp pairFst_mem_FP)
    (decoderSlabCase_unary.comp pairFst_mem_FP) (compressionRow_unary.comp pairFst_mem_FP)
    UnaryFn.idx (decoderSlabSign_fpPred.comp pairFst_mem_FP)
    (decoderDenominator_wordFn.comp pairFst_mem_FP)
    (fun y => decoderDenominator_bound (pairFst y))
    hX (fun y => decoderMatrixWords_eq (pairFst y))
    (fun y i _ j _ => decoderSlabMatrix_bound (pairFst y) i j)
    (fun y => decoderWorkingWidth_ge_slab (pairFst y))

/-- The lower endpoint of the decoded slab is computed in polynomial time. -/
theorem decoderSlabLower_wordFn : WordFn decoderWorkingWidth decoderSlabLower :=
  compressionSlabLower_wordFn (A := decoderSlabBudget) decoderWorkingWidth_unary
    (coordinateDimension_unary decoderRank_unary) decoderSlabCase_unary decoderDenominator_wordFn
    decoderRadiusNum_wordFn decoderErrorNum_wordFn decoderDenominator_bound
    decoderMatrixWords_mem_FP decoderMatrixWords_eq
    (fun z i _ j _ => decoderSlabMatrix_bound z i j) decoderWorkingWidth_ge_slab

/-- The upper endpoint of the decoded slab is computed in polynomial time. -/
theorem decoderSlabUpper_wordFn : WordFn decoderWorkingWidth decoderSlabUpper :=
  compressionSlabUpper_wordFn (A := decoderSlabBudget) decoderWorkingWidth_unary
    (coordinateDimension_unary decoderRank_unary) decoderSlabCase_unary decoderDenominator_wordFn
    decoderRadiusNum_wordFn decoderErrorNum_wordFn decoderDenominator_bound
    decoderMatrixWords_mem_FP decoderMatrixWords_eq
    (fun z i _ j _ => decoderSlabMatrix_bound z i j) decoderWorkingWidth_ge_slab

/-- The ambient box radius is computed in polynomial time. -/
theorem decoderSlabRadius_wordFn : WordFn decoderWorkingWidth decoderSlabRadius :=
  compressionSlabRadius_wordFn decoderWorkingWidth_unary
    (WordFn.ofNat decoderWorkingWidth_unary (coverBound_unary decoderRank_unary))
    decoderRadiusNum_wordFn

end Sandwich
