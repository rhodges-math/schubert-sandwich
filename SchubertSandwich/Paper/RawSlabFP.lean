import SchubertSandwich.Paper.RawInverseFP
import SchubertSandwich.LinearProgramming.Matrix.RowReductionFP
import SchubertSandwich.LinearProgramming.Matrix.SlabBoxFP

/-! # The bad-cube slab predicate uses the computed normal -/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming

attribute [local irreducible] inputDimension inputRank inputWordLength inputWordLabel
  inputOccurrenceCount rawCoefficientMatrix rawCoefficientValue rawTargetNumerator
  rawPredicateWidth rawPredicateDenominatorExponent rawPredicateEntryBudget
  rawPredicateVectorBudget rawSlabMagnitudeBudget

private theorem rawSlabMagnitudeBudget_eq (z : List Bool) :
    rawSlabMagnitudeBudget z = rawPredicateDenominatorExponent z +
      coordinateDimension (inputRank (verifierData z)) +
      inverseMinorExp (coordinateDimension (inputRank (verifierData z)))
        (rawPredicateEntryBudget z) + rawPredicateEntryBudget z +
      rawPredicateVectorBudget z + 28 + 4 * coordinateDimension (inputRank (verifierData z)) := by
  unfold rawSlabMagnitudeBudget
  rfl

private theorem rawSlab_bound {z : List Bool} {x : ℤ} {e : ℕ}
    (hx : |x| ≤ (2 : ℤ) ^ e) (he : e ≤ rawSlabMagnitudeBudget z) :
    |x| ≤ (2 : ℤ) ^ rawSlabMagnitudeBudget z :=
  hx.trans (pow_le_pow_right₀ (by norm_num) he)

/-- A normal coefficient is computed at the index read from the wire in polynomial time. -/
theorem rawSlabNormal_wordFn :
    WordFn (fun y => rawPredicateWidth (pairFst y)) (fun y =>
      let z := pairFst y
      let n := inputRank (verifierData z)
      let s := inputAccuracy (verifierData z)
      slabNormalNumerator (rawCoefficientMatrix z) (coordinateDimension n)
        (predicateDenominator n s) (pairSnd y).length) := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  have hd := coordinateDimension_unary hn
  refine slabNormalNumerator_wordFn
    (W := fun y => rawPredicateWidth (pairFst y))
    (Dim := fun y => coordinateDimension (inputRank (verifierData (pairFst y))))
    (Scale := fun y =>
      (predicateDenominator (inputRank (verifierData (pairFst y)))
        (inputAccuracy (verifierData (pairFst y))) : ℤ))
    (B := fun y => rawCoefficientMatrix (pairFst y))
    (X := fun y => rawCoefficientMatrixWords (pairFst y))
    (U := fun y => rawPredicateEntryBudget (pairFst y))
    (V := fun y => rawPredicateDenominatorExponent (pairFst y))
    (rawPredicateWidth_unary.comp pairFst_mem_FP) (hd.comp pairFst_mem_FP) UnaryFn.idx
    ((predicateDenominator_wordFn hn hs rawPredicateWidth_unary).comp pairFst_mem_FP)
    (fun y => rawPredicate_scalar_bound (pairFst y) _ le_rfl)
    (mem_FP_comp pairFst_mem_FP rawCoefficientMatrixWords_mem_FP) ?_
    (fun y i _ j _ => rawPredicate_matrix_bound (pairFst y) i j)
    (fun y => by
      have h := inverseTestWidth_action (rawPredicateWidth_ge_inverse (pairFst y))
      omega)
  intro y
  rfl

/-- The exact rational slab-box predicate is polynomial-time by cleared comparisons. -/
theorem rawSlabOuter_fpPred : FPPred fun z =>
    let n := inputRank (verifierData z)
    let s := inputAccuracy (verifierData z)
    let d := coordinateDimension n
    let D : ℤ := predicateDenominator n s
    slabBoxTest d D (coverBound n + 1) (predicateRadiusNum n s) (predicateErrorNum n s)
      (rawCoefficientMatrix z) (slabNormalNumerator (rawCoefficientMatrix z) d D)
      (fun i => rawTargetNumerator z i - rawCoefficientValue z i) := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  have hd := coordinateDimension_unary hn
  have hB := rawCoefficientMatrix_wordFn ctx₂_mem_FP
    (rawPredicateWidth_unary.comp ctx₂_mem_FP) UnaryFn.idx UnaryFn.idxOuter
    (fun y => rawPredicateWidth_ge_working (pairFst (pairFst y)))
  have hK : WordFn rawPredicateWidth
      (fun z => (coverBound (inputRank (verifierData z)) : ℤ) + 1) :=
    (WordFn.ofNat rawPredicateWidth_unary (coverBound_unary hn)).add
      (WordFn.const rawPredicateWidth_unary 1)
  apply slabBoxTest_fpPred (W := rawPredicateWidth)
    (N := fun z => coordinateDimension (inputRank (verifierData z)))
    (A := rawSlabMagnitudeBudget)
    (D := fun z => (predicateDenominator (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (K := fun z => (coverBound (inputRank (verifierData z)) : ℤ) + 1)
    (R := fun z => (predicateRadiusNum (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (E := fun z => (predicateErrorNum (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) : ℤ))
    (B := rawCoefficientMatrix) (L := fun z => slabNormalNumerator (rawCoefficientMatrix z)
      (coordinateDimension (inputRank (verifierData z)))
      (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z))))
    (X := fun z i => rawTargetNumerator z i - rawCoefficientValue z i)
    rawPredicateWidth_unary hd (predicateDenominator_wordFn hn hs rawPredicateWidth_unary)
    hK (predicateRadiusNum_wordFn hn hs rawPredicateWidth_unary)
    (predicateErrorNum_wordFn hn hs rawPredicateWidth_unary) hB rawSlabNormal_wordFn
    rawTargetDifference_wordFn
  · intro z
    apply rawSlab_bound (rawPredicate_scalar_bound z _ le_rfl)
    rw [rawSlabMagnitudeBudget_eq]
    omega
  · intro z
    have h := coverBound_succ_le_two_pow (inputRank (verifierData z))
    apply rawSlab_bound (e := 28 + 4 * coordinateDimension (inputRank (verifierData z)))
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast h
    · rw [rawSlabMagnitudeBudget_eq]
      omega
  · intro z
    apply rawSlab_bound (rawPredicate_scalar_bound z _ (predicateRadiusNum_le_denominator _ _))
    rw [rawSlabMagnitudeBudget_eq]
    omega
  · intro z
    apply rawSlab_bound (rawPredicate_scalar_bound z _
      ((predicateErrorNum_le_radius _ _).trans (predicateRadiusNum_le_denominator _ _)))
    rw [rawSlabMagnitudeBudget_eq]
    omega
  · intro z i j
    apply rawSlab_bound (rawPredicate_matrix_bound z i j)
    rw [rawSlabMagnitudeBudget_eq]
    omega
  · intro z i
    have hL := slabNormalNumerator_abs_le (d := coordinateDimension (inputRank (verifierData z)))
      (fun a _ b _ => rawPredicate_matrix_bound z a b)
      (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z)) : ℤ)
      (rawPredicate_scalar_bound z _ le_rfl) i
    apply rawSlab_bound hL
    rw [rawSlabMagnitudeBudget_eq]
    omega
  · intro z i
    apply rawSlab_bound (rawPredicate_vector_bound z i)
    rw [rawSlabMagnitudeBudget_eq]
    omega
  · exact rawPredicateWidth_ge_slab

end Sandwich
