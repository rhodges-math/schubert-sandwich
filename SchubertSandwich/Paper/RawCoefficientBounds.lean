import SchubertSandwich.Paper.RawCoefficientFP

/-!
# Unconditional binary size bounds for coefficient outputs

The integer-loop estimates apply before any validity or degree guard. They provide a single
polynomial exponent for value, Jacobian and marker outputs, including malformed inputs.
-/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming DyadicEvaluation

/-- A scalar magnitude exponent covering either parsed matrix stream. -/
def rawScalarMagnitudeBudget (z : List Bool) : ℕ :=
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  rotationProductWidth (evaluationPrecision n s) (sourcePrecision n s + 1) n
      (factorStreamLength false (inputTriple (verifierData z))) +
    rotationProductWidth (evaluationPrecision n s) (sourcePrecision n s + 1) n
      (factorStreamLength true (inputTriple (verifierData z)))

/-- One exponent for all three rescaled coefficient families. -/
def rawCoefficientMagnitudeBudget (z : List Bool) : ℕ :=
  3 * inputRank (verifierData z) +
    evaluationPrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)) +
    2 * rawScalarMagnitudeBudget z + 10 + rawCoefficientScaleExponent z

/-- Both parsed scalar magnitude budgets are computed in polynomial time in unary. -/
theorem rawScalarMagnitudeBudget_unary : UnaryFn rawScalarMagnitudeBudget := by
  have hz := mem_FP_comp verifierInput_mem_FP inputTriple_mem_FP
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  have ha := evaluationPrecision_unary hn hs
  have hL := (sourcePrecision_unary hn hs).add (UnaryFn.const 1)
  exact (rotationProductWidth_unary ha hL hn (factorStreamLength_unary false hz)).add
    (rotationProductWidth_unary ha hL hn (factorStreamLength_unary true hz))

/-- The shared rescaled coefficient magnitude budget is polynomial-time in unary. -/
theorem rawCoefficientMagnitudeBudget_unary : UnaryFn rawCoefficientMagnitudeBudget := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  exact ((((((UnaryFn.const 3).mul hn).add (evaluationPrecision_unary hn hs)).add
    ((UnaryFn.const 2).mul rawScalarMagnitudeBudget_unary)).add (UnaryFn.const 10)).add
      rawCoefficientScaleExponent_unary)

/-- Every raw scalar output meets the common exponent on every natural query. -/
theorem rawEntryNumerator_abs_le (imag third : Bool) (z : List Bool) (c i j : ℕ) :
    |rawEntryNumerator imag third z c i j| ≤ (2 : ℤ) ^ rawScalarMagnitudeBudget z := by
  have h := sourceCenterEntryNumerator_abs_le imag third (inputTriple (verifierData z))
    (inputAccuracy (verifierData z))
    (sourceIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (verifierWitness z)) c i j
  refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
  change rotationProductWidth
    (evaluationPrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
    (sourcePrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)) + 1)
    (inputRank (verifierData z)) (factorStreamLength third (inputTriple (verifierData z))) ≤ _
  cases third <;> dsimp only [rawScalarMagnitudeBudget] <;> omega

/-- Every raw value numerator meets the shared coefficient exponent. -/
theorem rawCoefficientValue_abs_le (z : List Bool) (row : ℕ) :
    |rawCoefficientValue z row| ≤ (2 : ℤ) ^ rawCoefficientMagnitudeBudget z := by
  have h := integerTargetNumerator_rescale_abs_le (inputRank (verifierData z))
    (rawScalarMagnitudeBudget z) (rawCoefficientScaleExponent z)
    (fun b => rawEntryNumerator false b z 0) (fun b => rawEntryNumerator true b z 0)
    (fun b i j => rawEntryNumerator_abs_le false b z 0 i j)
    (fun b i j => rawEntryNumerator_abs_le true b z 0 i j) row
  exact h.trans (pow_le_pow_right₀ (by norm_num) (by
    unfold rawCoefficientMagnitudeBudget
    omega))

/-- Every raw Jacobian numerator meets the shared exponent, including padding queries. -/
theorem rawCoefficientMatrix_abs_le (z : List Bool) (row col : ℕ) :
    |rawCoefficientMatrix z row col| ≤ (2 : ℤ) ^ rawCoefficientMagnitudeBudget z := by
  have h := integerTargetNumerator_rescale_abs_le (inputRank (verifierData z))
    (rawScalarMagnitudeBudget z) (rawCoefficientScaleExponent z)
    (fun b => rawEntryNumerator false b z (col + 1))
    (fun b => rawEntryNumerator true b z (col + 1))
    (fun b i j => rawEntryNumerator_abs_le false b z (col + 1) i j)
    (fun b i j => rawEntryNumerator_abs_le true b z (col + 1) i j) row
  exact h.trans (pow_le_pow_right₀ (by norm_num) (by
    unfold rawCoefficientMagnitudeBudget
    omega))

/-- The complete raw marker numerator meets the same shared exponent. -/
theorem rawCoefficientMarker_abs_le (z : List Bool) :
    |rawCoefficientMarker z| ≤ (2 : ℤ) ^ rawCoefficientMagnitudeBudget z :=
  integerTraceMarkerNumerator.rescale_bound (inputRank (verifierData z))
    (evaluationPrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
    (rawScalarMagnitudeBudget z) (rawCoefficientScaleExponent z)
    (fun b => rawEntryNumerator false b z 0)
    (fun b i j => rawEntryNumerator_abs_le false b z 0 i j)

end Sandwich
