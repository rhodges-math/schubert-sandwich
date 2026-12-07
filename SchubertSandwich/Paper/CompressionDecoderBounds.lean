import SchubertSandwich.Paper.CompressionDecoder
import SchubertSandwich.LinearProgramming.Matrix.SlabBoxFP

/-! # Signed word bounds for the seed decoder

A common magnitude exponent for the input coefficients, intervals, and offsets
bounds every expression in the decoder. The estimates include out-of-range codes,
before the final check on the grid and slab.
-/

namespace Sandwich

open Complexity LinearProgramming

/-- One exponent bounds the decoded scalars before grid division and row evaluation. -/
structure DecoderPrimitiveBounds (code : List Bool) (e : ℕ) : Prop where
  /-- The coordinate count is at most the base exponent. -/
  dimension : coordinateDimension (decoderRank code) ≤ e
  /-- Every fitted value numerator has the base magnitude bound. -/
  value : ∀ i, |rawCoefficientValue (compressionWire code) i| ≤ (2 : ℤ) ^ e
  /-- Every homogeneous row entry has the base magnitude bound. -/
  row : ∀ i, |decoderSlabRow code i| ≤ (2 : ℤ) ^ e
  /-- The lower endpoint has the base magnitude bound. -/
  lower : |decoderSlabLower code| ≤ (2 : ℤ) ^ e
  /-- The upper endpoint has the base magnitude bound. -/
  upper : |decoderSlabUpper code| ≤ (2 : ℤ) ^ e
  /-- The ambient radius has the base magnitude bound. -/
  radius : |decoderSlabRadius code| ≤ (2 : ℤ) ^ e
  /-- The first grid center has the base magnitude bound. -/
  base : |decoderGridBase code| ≤ (2 : ℤ) ^ e
  /-- The grid step has the base magnitude bound. -/
  step : |decoderGridStep code| ≤ (2 : ℤ) ^ e
  /-- Every nonpivot offset has the base magnitude bound. -/
  offset : ∀ i, |(shortSeedOrdinary (decoderRank code)
    (sourcePrecision (decoderRank code) (decoderAccuracy code)) (pairSnd code) i : ℤ)| ≤
      (2 : ℤ) ^ e
  /-- The pivot offset has the base magnitude bound. -/
  pivotOffset : |(shortSeedPivot (decoderRank code)
    (sourcePrecision (decoderRank code) (decoderAccuracy code)) (pairSnd code) : ℤ)| ≤
      (2 : ℤ) ^ e

namespace DecoderPrimitiveBounds

variable {code : List Bool} {e : ℕ}

private theorem raise_bound {v : ℤ} {a b : ℕ} (hv : |v| ≤ (2 : ℤ) ^ a) (hab : a ≤ b) :
    |v| ≤ (2 : ℤ) ^ b := hv.trans (pow_le_pow_right₀ (by norm_num) hab)

/-- Subtracting the ambient radius and origin costs a linear exponent. -/
theorem ordinaryDividend (h : DecoderPrimitiveBounds code e) (i : ℕ) :
    |rawCoefficientValue (compressionWire code) i - decoderSlabRadius code -
      decoderGridBase code| ≤ (2 : ℤ) ^ (3 * e + 2) := by
  simpa only [show e + e + 1 + e + 1 = 3 * e + 2 by omega] using
    abs_sub_le_two_pow (abs_sub_le_two_pow (h.value i) h.radius) h.base

/-- The nonpivot index fits a common bound after offset addition. -/
theorem ordinaryIndex (h : DecoderPrimitiveBounds code e) (i : ℕ) :
    |decoderOrdinaryIndex code i| ≤ (2 : ℤ) ^ (5 * e + 5) := by
  unfold decoderOrdinaryIndex
  dsimp only
  simpa only [show 3 * e + 2 + e + 2 + e + 1 = 5 * e + 5 by omega] using
    abs_add_le_two_pow (abs_gridCeilQuotient_le (h.ordinaryDividend i) h.step)
      (h.offset (nonpivotOrdinal (decoderPivot code) i))

/-- Converting a grid index to its residual numerator gives a linear exponent. -/
theorem residual (h : DecoderPrimitiveBounds code e) {index : ℤ} {a : ℕ}
    (hi : |index| ≤ (2 : ℤ) ^ a) (i : ℕ) :
    |decoderCoordinate code index - rawCoefficientValue (compressionWire code) i| ≤
      (2 : ℤ) ^ (3 * e + a + 2) := by
  unfold decoderCoordinate
  simpa only [show e + (e + a) + 1 + e + 1 = 3 * e + a + 2 by omega] using
    abs_sub_le_two_pow (abs_add_le_two_pow h.base (abs_mul_le_two_pow h.step hi)) (h.value i)

/-- Summing the nonpivot actions stays within the uniform signed budget. -/
theorem rowRest (h : DecoderPrimitiveBounds code e) :
    |decoderRowRest code| ≤ (2 : ℤ) ^ (10 * e + 7) := by
  unfold decoderRowRest
  apply raise_bound (abs_sum_range_le_two_pow (a := 9 * e + 7) ?_)
    (by have hd := h.dimension; omega)
  intro i _
  split_ifs
  · simp only [abs_zero]
    positivity
  · simpa only [show e + (3 * e + (5 * e + 5) + 2) = 9 * e + 7 by omega] using
      abs_mul_le_two_pow (h.row i) (h.residual (h.ordinaryIndex i) i)

/-- The pivot numerator fits the linear bound obtained from the nonpivot sum. -/
theorem pivotDividend (h : DecoderPrimitiveBounds code e) (i : ℕ) :
    |pivotGridNumerator (decoderGridBase code) (rawCoefficientValue (compressionWire code) i)
      (decoderSlabRow code i) (decoderSlabLower code) (decoderSlabUpper code)
      (decoderRowRest code)| ≤ (2 : ℤ) ^ (14 * e + 10) := by
  simpa only [show 4 * e + (10 * e + 7) + 3 = 14 * e + 10 by omega] using
    abs_pivotGridNumerator_le h.base (h.value i) (h.row i) h.lower h.upper h.rowRest

/-- The pivot denominator is a product of two bounded integers. -/
theorem pivotDivisor (h : DecoderPrimitiveBounds code e) (i : ℕ) :
    |pivotGridDenominator (decoderGridStep code) (decoderSlabRow code i)| ≤ (2 : ℤ) ^ (2 * e) := by
  simpa only [pivotGridDenominator, two_mul] using
    abs_mul_le_two_pow h.step (abs_abs_le_two_pow (h.row i))

/-- Every decoded index is bounded before the final grid test. -/
theorem index (h : DecoderPrimitiveBounds code e) (i : ℕ) :
    |decoderIndex code i| ≤ (2 : ℤ) ^ (17 * e + 13) := by
  unfold decoderIndex
  split_ifs
  · dsimp only
    simpa only [show 14 * e + 10 + 2 * e + 2 + e + 1 = 17 * e + 13 by omega] using
      abs_add_le_two_pow (abs_gridCeilQuotient_le (h.pivotDividend i) (h.pivotDivisor i))
        h.pivotOffset
  · exact raise_bound (h.ordinaryIndex i) (by omega)

/-- The final grid residual has a common bound for all coordinates. -/
theorem finalResidual (h : DecoderPrimitiveBounds code e) (i : ℕ) :
    |decoderCoordinate code (decoderIndex code i) -
      rawCoefficientValue (compressionWire code) i| ≤ (2 : ℤ) ^ (20 * e + 15) := by
  simpa only [show 3 * e + (17 * e + 13) + 2 = 20 * e + 15 by omega] using
    h.residual (h.index i) i

/-- Checking the full cleared row uses the same polynomial working width. -/
theorem rowValue (h : DecoderPrimitiveBounds code e) :
    |decoderRowValue code| ≤ (2 : ℤ) ^ (31 * e + 23) := by
  unfold decoderRowValue
  simpa only [show 10 * e + 7 + (e + (20 * e + 15)) + 1 = 31 * e + 23 by omega] using
    abs_add_le_two_pow h.rowRest
      (abs_mul_le_two_pow (h.row (decoderPivot code)) (h.finalResidual (decoderPivot code)))

end DecoderPrimitiveBounds
end Sandwich
