import SchubertSandwich.Paper.RawCoefficientBounds
import SchubertSandwich.Paper.RawTargetData
import SchubertSandwich.Paper.OuterPredicateBounds
import SchubertSandwich.LinearProgramming.Matrix.InversePredicates

/-!
# One polynomial arithmetic width for the verifier

The width contains the scalar evaluation programs, Gram inversion, inverse and slab
tests, marker comparisons and guarded binary slot comparisons.
-/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming

attribute [local irreducible] inputDimension inputRank inputWordLength inputWordLabel
  inputOccurrenceCount tailWord tailOccurrenceOffset factorStreamLength firstWordQuery
  streamIsPhase streamIsAdjoint streamActive streamRadial streamAngular

/-- A common magnitude exponent for coefficient and target outputs. -/
def rawPredicateEntryBudget (z : List Bool) : ℕ :=
  rawCoefficientMagnitudeBudget z + rawPredicateDenominatorExponent z

/-- A magnitude exponent for every target-minus-value numerator. -/
def rawPredicateVectorBudget (z : List Bool) : ℕ := 2 * rawPredicateEntryBudget z + 1

/-- A magnitude exponent for the slab normal, matrix, action vector and scalar numerators. -/
def rawSlabMagnitudeBudget (z : List Bool) : ℕ :=
  let d := coordinateDimension (inputRank (verifierData z))
  let u := rawPredicateEntryBudget z
  rawPredicateDenominatorExponent z + d + inverseMinorExp d u + u +
    rawPredicateVectorBudget z + 28 + 4 * d

/-- A single total polynomial working width for both predicates. -/
def rawPredicateWidth (z : List Bool) : ℕ :=
  let n := inputRank (verifierData z)
  let u := rawPredicateEntryBudget z
  let q := rawPredicateDenominatorExponent z
  rawCoefficientWorkingWidth z +
    inverseTestWidth (coordinateDimension n) u q q q q q (rawPredicateVectorBudget z) +
    12 * (coordinateDimension n + rawSlabMagnitudeBudget z + 1) +
    4 * u + 4 * q + 4 * slotBits n + 32

/-- The combined entry budget is polynomial-time in unary. -/
theorem rawPredicateEntryBudget_unary : UnaryFn rawPredicateEntryBudget :=
  rawCoefficientMagnitudeBudget_unary.add rawPredicateDenominatorExponent_unary

/-- The target-minus-value budget is polynomial-time in unary. -/
theorem rawPredicateVectorBudget_unary : UnaryFn rawPredicateVectorBudget :=
  ((UnaryFn.const 2).mul rawPredicateEntryBudget_unary).add (UnaryFn.const 1)

/-- The slab magnitude budget is computed in polynomial time in unary. -/
theorem rawSlabMagnitudeBudget_unary : UnaryFn rawSlabMagnitudeBudget := by
  have hd := coordinateDimension_unary (inputRank_unary.comp verifierInput_mem_FP)
  have hu := rawPredicateEntryBudget_unary
  exact (((((rawPredicateDenominatorExponent_unary.add hd).add
    (inverseMinorExp_unary hd hu)).add hu).add rawPredicateVectorBudget_unary).add
    (UnaryFn.const 28)).add ((UnaryFn.const 4).mul hd)

/-- The complete verifier arithmetic width is polynomial-time in unary. -/
theorem rawPredicateWidth_unary : UnaryFn rawPredicateWidth := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hd := coordinateDimension_unary hn
  have hq := rawPredicateDenominatorExponent_unary
  have hu := rawPredicateEntryBudget_unary
  have hinv := inverseTestWidth_unary hd hu hq hq hq hq hq rawPredicateVectorBudget_unary
  have houter := (UnaryFn.const 12).mul
    ((hd.add rawSlabMagnitudeBudget_unary).add (UnaryFn.const 1))
  exact ((((((rawCoefficientWorkingWidth_unary.add hinv).add houter).add
    ((UnaryFn.const 4).mul hu)).add ((UnaryFn.const 4).mul hq)).add
    ((UnaryFn.const 4).mul (slotBits_unary hn))).add (UnaryFn.const 32))

/-- The common predicate width contains every scalar evaluator program. -/
theorem rawPredicateWidth_ge_working (z : List Bool) :
    rawCoefficientWorkingWidth z ≤ rawPredicateWidth z := by
  dsimp only [rawPredicateWidth]
  omega

/-- The common predicate width contains the complete inversion and strict-test budget. -/
theorem rawPredicateWidth_ge_inverse (z : List Bool) :
    inverseTestWidth (coordinateDimension (inputRank (verifierData z)))
      (rawPredicateEntryBudget z) (rawPredicateDenominatorExponent z)
      (rawPredicateDenominatorExponent z) (rawPredicateDenominatorExponent z)
      (rawPredicateDenominatorExponent z) (rawPredicateDenominatorExponent z)
      (rawPredicateVectorBudget z) ≤ rawPredicateWidth z := by
  dsimp only [rawPredicateWidth]
  omega

/-- The common predicate width contains both cleared slab comparison budgets. -/
theorem rawPredicateWidth_ge_slab (z : List Bool) :
    12 * (coordinateDimension (inputRank (verifierData z)) + rawSlabMagnitudeBudget z + 1) ≤
      rawPredicateWidth z := by
  dsimp only [rawPredicateWidth]
  omega

/-- Ordinary final comparisons fit with signed guard bits in the common width. -/
theorem rawPredicateWidth_ge_comparisons (z : List Bool) :
    3 * rawPredicateEntryBudget z + 3 * rawPredicateDenominatorExponent z +
      3 * slotBits (inputRank (verifierData z)) + 10 ≤ rawPredicateWidth z := by
  dsimp only [rawPredicateWidth]
  omega

/-- Every coefficient matrix entry satisfies the combined magnitude budget. -/
theorem rawPredicate_matrix_bound (z : List Bool) (i j : ℕ) :
    |rawCoefficientMatrix z i j| ≤ (2 : ℤ) ^ rawPredicateEntryBudget z :=
  (rawCoefficientMatrix_abs_le z i j).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

/-- Every value entry satisfies the combined magnitude budget. -/
theorem rawPredicate_value_bound (z : List Bool) (i : ℕ) :
    |rawCoefficientValue z i| ≤ (2 : ℤ) ^ rawPredicateEntryBudget z :=
  (rawCoefficientValue_abs_le z i).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

/-- Every target entry satisfies the combined magnitude budget. -/
theorem rawPredicate_target_bound (z : List Bool) (i : ℕ) :
    |rawTargetNumerator z i| ≤ (2 : ℤ) ^ rawPredicateEntryBudget z := by
  have h : |rawTargetNumerator z i| ≤ (2 : ℤ) ^ rawPredicateDenominatorExponent z := by
    simpa only [predicateDenominator, Nat.cast_pow, Nat.cast_ofNat,
      rawPredicateDenominatorExponent] using (rawTargetNumerator_abs_lt z i).le
  apply h.trans
  apply pow_le_pow_right₀ (by norm_num)
  change rawPredicateDenominatorExponent z ≤
    rawCoefficientMagnitudeBudget z + rawPredicateDenominatorExponent z
  exact Nat.le_add_left _ _

/-- Target-minus-value numerators have the declared action-vector magnitude budget. -/
theorem rawPredicate_vector_bound (z : List Bool) (i : ℕ) :
    |rawTargetNumerator z i - rawCoefficientValue z i| ≤
      (2 : ℤ) ^ rawPredicateVectorBudget z := by
  rw [rawPredicateVectorBudget, two_mul]
  exact abs_sub_le_two_pow (rawPredicate_target_bound z i) (rawPredicate_value_bound z i)

/-- Every natural scalar bounded by the common denominator meets its exact exponent. -/
theorem rawPredicate_scalar_bound (z : List Bool) (c : ℕ)
    (hc : c ≤ predicateDenominator (inputRank (verifierData z))
      (inputAccuracy (verifierData z))) :
    |(c : ℤ)| ≤ (2 : ℤ) ^ rawPredicateDenominatorExponent z := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hc

end Sandwich
