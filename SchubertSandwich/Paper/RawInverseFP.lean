import SchubertSandwich.Paper.RawPredicateWidths
import SchubertSandwich.LinearProgramming.Matrix.InverseInnerFP
import SchubertSandwich.LinearProgramming.Matrix.InverseOuterFP

/-!
# Polynomial-time conditioning and inverse-box tests

The matrix is serialized from the coefficient words. Gram inversion and all cleared
integer comparisons use the single proved polynomial working width.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming

attribute [local irreducible] inputDimension inputRank inputWordLength inputWordLabel
  inputOccurrenceCount tailWord tailOccurrenceOffset factorStreamLength firstWordQuery
  streamIsPhase streamIsAdjoint streamActive streamRadial streamAngular

/-- Serialize the integer Jacobian at the common verifier width. -/
def rawCoefficientMatrixWords (z : List Bool) : List Bool :=
  matStr (rawPredicateWidth z) (rawCoefficientMatrix z)
    (coordinateDimension (inputRank (verifierData z)))
    (coordinateDimension (inputRank (verifierData z)))

/-- The serialized Jacobian is produced in polynomial time. -/
theorem rawCoefficientMatrixWords_mem_FP : rawCoefficientMatrixWords ∈ FP := by
  have hd := coordinateDimension_unary (inputRank_unary.comp verifierInput_mem_FP)
  apply matStr_mem_FP (W := rawPredicateWidth) (M := rawCoefficientMatrix) hd hd
  exact rawCoefficientMatrix_wordFn pairFst_mem_FP
    (rawPredicateWidth_unary.comp pairFst_mem_FP)
    (UnaryFn.idx.div (hd.comp pairFst_mem_FP))
    (UnaryFn.idx.mod (hd.comp pairFst_mem_FP))
    (fun y => rawPredicateWidth_ge_working (pairFst y))

/-- The conditioning test is a total polynomial-time predicate. -/
theorem rawInverseGood_fpPred : FPPred fun z =>
    inverseGoodTest (rawCoefficientMatrix z) (coordinateDimension (inputRank (verifierData z)))
      (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (predicateGoodNum (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z))) := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  have hden := predicateDenominator_wordFn hn hs rawPredicateWidth_unary
  apply inverseGoodTest_fpPred (W := rawPredicateWidth)
    (D := fun z => coordinateDimension (inputRank (verifierData z)))
    (B := rawCoefficientMatrix) (X := rawCoefficientMatrixWords)
    (Scale := fun z => (predicateDenominator (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Budget := fun z => (predicateGoodNum (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Denom := fun z => (predicateDenominator (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (U := rawPredicateEntryBudget) (V := rawPredicateDenominatorExponent)
    (T := rawPredicateDenominatorExponent) (Q := rawPredicateDenominatorExponent)
    (R := rawPredicateDenominatorExponent) (E := rawPredicateDenominatorExponent)
    (Z := rawPredicateVectorBudget) rawPredicateWidth_unary (coordinateDimension_unary hn)
    hden (predicateGoodNum_wordFn hn hs rawPredicateWidth_unary) hden
    (fun z => rawPredicate_scalar_bound z _ le_rfl)
    (fun z => rawPredicate_scalar_bound z _ (predicateGoodNum_le_denominator _ _))
    (fun z => rawPredicate_scalar_bound z _ le_rfl)
    rawCoefficientMatrixWords_mem_FP (fun _ => rfl)
    (fun z i _ j _ => rawPredicate_matrix_bound z i j) rawPredicateWidth_ge_inverse

/-- The target fields fit the common arithmetic width. -/
theorem rawPredicateWidth_ge_target_field (z : List Bool) :
    targetCoordinateBits (inputRank (verifierData z)) (inputAccuracy (verifierData z)) ≤
      rawPredicateWidth z := by
  have h := rawPredicateWidth_ge_comparisons z
  have hq : targetPrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)) ≤
      rawPredicateDenominatorExponent z := by
    dsimp only [rawPredicateDenominatorExponent]
    omega
  exact (Nat.sub_le _ _).trans (hq.trans (by omega))

/-- Read a target-minus-value numerator at an indexed coordinate. -/
theorem rawTargetDifference_wordFn :
    WordFn (fun y => rawPredicateWidth (pairFst y)) fun y =>
      rawTargetNumerator (pairFst y) (pairSnd y).length -
        rawCoefficientValue (pairFst y) (pairSnd y).length :=
  (rawTargetNumerator_wordFn pairFst_mem_FP
    (rawPredicateWidth_unary.comp pairFst_mem_FP) UnaryFn.idx
    (fun y => rawPredicateWidth_ge_target_field (pairFst y))).sub
      (rawCoefficientValue_wordFn pairFst_mem_FP
        (rawPredicateWidth_unary.comp pairFst_mem_FP) UnaryFn.idx
        (fun y => rawPredicateWidth_ge_working (pairFst y)))

/-- The strict inner test is a total polynomial-time predicate. -/
theorem rawInverseInner_fpPred : FPPred fun z =>
    inverseInnerTest (rawCoefficientMatrix z) (coordinateDimension (inputRank (verifierData z)))
      (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (predicateRadiusNum (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (predicateErrorNum (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (fun i => rawTargetNumerator z i - rawCoefficientValue z i) := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  apply inverseInnerTest_fpPred (W := rawPredicateWidth)
    (D := fun z => coordinateDimension (inputRank (verifierData z)))
    (B := rawCoefficientMatrix) (Encoded := rawCoefficientMatrixWords)
    (Scale := fun z => (predicateDenominator (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Radius := fun z => (predicateRadiusNum (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Error := fun z => (predicateErrorNum (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Vector := fun z i => rawTargetNumerator z i - rawCoefficientValue z i)
    (U := rawPredicateEntryBudget) (V := rawPredicateDenominatorExponent)
    (T := rawPredicateDenominatorExponent) (Q := rawPredicateDenominatorExponent)
    (RB := rawPredicateDenominatorExponent) (EB := rawPredicateDenominatorExponent)
    (Z := rawPredicateVectorBudget) rawPredicateWidth_unary (coordinateDimension_unary hn)
    (predicateDenominator_wordFn hn hs rawPredicateWidth_unary)
    (predicateRadiusNum_wordFn hn hs rawPredicateWidth_unary)
    (predicateErrorNum_wordFn hn hs rawPredicateWidth_unary)
    (fun z => rawPredicate_scalar_bound z _ le_rfl)
    (fun z => rawPredicate_scalar_bound z _ (predicateRadiusNum_le_denominator _ _))
    (fun z => rawPredicate_scalar_bound z _
      ((predicateErrorNum_le_radius _ _).trans (predicateRadiusNum_le_denominator _ _)))
    rawCoefficientMatrixWords_mem_FP (fun _ => rfl)
    (fun z i _ j _ => rawPredicate_matrix_bound z i j) rawTargetDifference_wordFn
    (fun z i _ => rawPredicate_vector_bound z i) rawPredicateWidth_ge_inverse

/-- The closed outer inverse-box test is a total polynomial-time predicate. -/
theorem rawInverseOuter_fpPred : FPPred fun z =>
    inverseOuterTest (rawCoefficientMatrix z) (coordinateDimension (inputRank (verifierData z)))
      (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (predicateRadiusNum (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (predicateErrorNum (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (fun i => rawTargetNumerator z i - rawCoefficientValue z i) := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  apply inverseOuterTest_fpPred (W := rawPredicateWidth)
    (D := fun z => coordinateDimension (inputRank (verifierData z)))
    (B := rawCoefficientMatrix) (Encoded := rawCoefficientMatrixWords)
    (Scale := fun z => (predicateDenominator (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Radius := fun z => (predicateRadiusNum (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Error := fun z => (predicateErrorNum (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (Vector := fun z i => rawTargetNumerator z i - rawCoefficientValue z i)
    (U := rawPredicateEntryBudget) (V := rawPredicateDenominatorExponent)
    (T := rawPredicateDenominatorExponent) (Q := rawPredicateDenominatorExponent)
    (RB := rawPredicateDenominatorExponent) (EB := rawPredicateDenominatorExponent)
    (Z := rawPredicateVectorBudget) rawPredicateWidth_unary (coordinateDimension_unary hn)
    (predicateDenominator_wordFn hn hs rawPredicateWidth_unary)
    (predicateRadiusNum_wordFn hn hs rawPredicateWidth_unary)
    (predicateErrorNum_wordFn hn hs rawPredicateWidth_unary)
    (fun z => rawPredicate_scalar_bound z _ le_rfl)
    (fun z => rawPredicate_scalar_bound z _ (predicateRadiusNum_le_denominator _ _))
    (fun z => rawPredicate_scalar_bound z _
      ((predicateErrorNum_le_radius _ _).trans (predicateRadiusNum_le_denominator _ _)))
    rawCoefficientMatrixWords_mem_FP (fun _ => rfl)
    (fun z i _ j _ => rawPredicate_matrix_bound z i j) rawTargetDifference_wordFn
    (fun z i _ => rawPredicate_vector_bound z i) rawPredicateWidth_ge_inverse

end Sandwich
