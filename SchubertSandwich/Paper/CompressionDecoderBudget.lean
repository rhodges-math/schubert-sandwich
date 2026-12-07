import SchubertSandwich.Paper.CompressionDecoderBounds
import SchubertSandwich.Paper.CompressionSlabBounds
import SchubertSandwich.Paper.RawPredicateWidths

/-! # Polynomial working width of the seed decoder

The input magnitude bounds from coefficient evaluation apply before any length or
range check. A single unary working width covers the cleared slab and every quotient
and signed comparison of the seed decoder.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

/-- One exponent bounds the input coefficients and scalars of the slab computation. -/
def decoderSlabBudget (code : List Bool) : ℕ :=
  rawPredicateEntryBudget (compressionWire code) +
    targetPrecision (decoderRank code) (decoderAccuracy code) +
    sourcePrecision (decoderRank code) (decoderAccuracy code) + 31 +
    4 * coordinateDimension (decoderRank code)

/-- The slab computation's input magnitude exponent is polynomial-time in unary. -/
theorem decoderSlabBudget_unary : UnaryFn decoderSlabBudget :=
  ((((rawPredicateEntryBudget_unary.comp compressionWire_mem_FP).add
    (targetPrecision_unary decoderRank_unary decoderAccuracy_unary)).add
      (sourcePrecision_unary decoderRank_unary decoderAccuracy_unary)).add (UnaryFn.const 31)).add
    ((UnaryFn.const 4).mul (coordinateDimension_unary decoderRank_unary))

/-- A base budget for the coefficient and offset magnitudes used in the decoder. -/
def decoderBaseBudget (code : List Bool) : ℕ :=
  let n := decoderRank code
  let p := sourcePrecision n (decoderAccuracy code)
  compressionSlabWidth (coordinateDimension n) (decoderSlabBudget code) +
    rawPredicateWidth (compressionWire code) + 3 * p + compressionOverhead n +
    coordinateDimension n + 64

/-- The base budget is polynomial-time from the already bounded scalar widths. -/
theorem decoderBaseBudget_unary : UnaryFn decoderBaseBudget := by
  have hd := coordinateDimension_unary decoderRank_unary
  have hp := sourcePrecision_unary decoderRank_unary decoderAccuracy_unary
  exact (((((compressionSlabWidth_unary hd decoderSlabBudget_unary).add
    (rawPredicateWidth_unary.comp compressionWire_mem_FP)).add ((UnaryFn.const 3).mul hp)).add
      (compressionOverhead_unary decoderRank_unary)).add hd).add (UnaryFn.const 64)

/-- The number of bits in a target coordinate is polynomial-time in unary. -/
theorem decoderTargetBits_unary :
    UnaryFn fun z => targetCoordinateBits (decoderRank z) (decoderAccuracy z) :=
  targetCoordinateBits_unary decoderRank_unary decoderAccuracy_unary

/-- The base magnitude budget includes every target-coordinate bit. -/
theorem decoderTargetBits_bound (code : List Bool) :
    targetCoordinateBits (decoderRank code) (decoderAccuracy code) ≤ decoderBaseBudget code := by
  unfold targetCoordinateBits targetPrecision decoderBaseBudget
  dsimp only
  omega

/-- The single signed output width used by the decoder. -/
def decoderWorkingWidth (code : List Bool) : ℕ := 64 * (decoderBaseBudget code + 1)

/-- The chosen working width is polynomial-time in unary. -/
theorem decoderWorkingWidth_unary : UnaryFn decoderWorkingWidth :=
  (UnaryFn.const 64).mul (decoderBaseBudget_unary.add (UnaryFn.const 1))

/-- The decoder width dominates the minimum width of the homogeneous slab programs. -/
theorem decoderWorkingWidth_ge_slab (code : List Bool) :
    compressionSlabWidth (coordinateDimension (decoderRank code)) (decoderSlabBudget code) ≤
      decoderWorkingWidth code := by
  unfold decoderWorkingWidth decoderBaseBudget
  dsimp only
  omega

/-- The decoder width dominates the previous coefficient evaluator width. -/
theorem decoderWorkingWidth_ge_raw (code : List Bool) :
    rawPredicateWidth (compressionWire code) ≤ decoderWorkingWidth code := by
  unfold decoderWorkingWidth decoderBaseBudget
  dsimp only
  omega

/-- The decoder has room for both sign and strictness guard bits. -/
theorem decoderWorkingWidth_ge_two (code : List Bool) : 2 ≤ decoderWorkingWidth code := by
  unfold decoderWorkingWidth
  omega

private theorem abs_pow_raise {v : ℤ} {a b : ℕ} (h : |v| ≤ (2 : ℤ) ^ a) (h' : a ≤ b) :
    |v| ≤ (2 : ℤ) ^ b := h.trans (pow_le_pow_right₀ (by norm_num) h')

/-- The coefficient matrix has the declared slab input magnitude bound. -/
theorem decoderSlabMatrix_bound (code : List Bool) (i j : ℕ) :
    |rawCoefficientMatrix (compressionWire code) i j| ≤ (2 : ℤ) ^ decoderSlabBudget code :=
  abs_pow_raise (rawPredicate_matrix_bound _ i j) (by unfold decoderSlabBudget; omega)

/-- A nonnegative scalar below the common denominator has the declared input bound. -/
theorem decoderSlabScalar_bound (code : List Bool) (a : ℕ)
    (ha : a ≤ predicateDenominator (decoderRank code) (decoderAccuracy code)) :
    |(a : ℤ)| ≤ (2 : ℤ) ^ decoderSlabBudget code := by
  have hscalar : |(a : ℤ)| ≤
      (2 : ℤ) ^ (targetPrecision (decoderRank code) (decoderAccuracy code) +
        sourcePrecision (decoderRank code) (decoderAccuracy code) + 3) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast ha
  apply abs_pow_raise hscalar
  unfold decoderSlabBudget
  omega

/-- The scalar derivative bound satisfies the slab input magnitude bound. -/
theorem decoderSlabCover_bound (code : List Bool) :
    |(coverBound (decoderRank code) : ℤ)| ≤ (2 : ℤ) ^ decoderSlabBudget code := by
  apply abs_pow_raise (a := 28 + 4 * coordinateDimension (decoderRank code))
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.le_succ _).trans (coverBound_succ_le_two_pow (decoderRank code))
  · unfold decoderSlabBudget
    omega

/-- All primitive fields of the decoder satisfy its common magnitude budget. -/
theorem decoderPrimitiveBounds (code : List Bool) :
    DecoderPrimitiveBounds code (decoderBaseBudget code) := by
  let n := decoderRank code
  let s := decoderAccuracy code
  let p := sourcePrecision n s
  let d := coordinateDimension n
  let a := decoderSlabBudget code
  let e := decoderBaseBudget code
  have he : compressionSlabWidth d a + rawPredicateWidth (compressionWire code) +
      3 * p + compressionOverhead n + d + 64 = e := rfl
  have hsmall : compressionSlabMagnitude d a ≤ e := by
    unfold compressionSlabWidth at he
    omega
  have ha : a ≤ e := by
    unfold compressionSlabMagnitude at hsmall
    omega
  have haRaw : rawPredicateEntryBudget (compressionWire code) ≤ a := by
    dsimp [a, decoderSlabBudget]
    omega
  have hd : d ≤ e := by omega
  have hD : |decoderDenominator code| ≤ (2 : ℤ) ^ a :=
    decoderSlabScalar_bound code _ le_rfl
  have hR : |decoderRadiusNum code| ≤ (2 : ℤ) ^ a :=
    decoderSlabScalar_bound code _ (predicateRadiusNum_le_denominator n s)
  have hE : |decoderErrorNum code| ≤ (2 : ℤ) ^ a :=
    decoderSlabScalar_bound code _
      ((predicateErrorNum_le_radius n s).trans (predicateRadiusNum_le_denominator n s))
  have hB i (_ : i < d) j (_ : j < d) := decoderSlabMatrix_bound code i j
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact abs_pow_raise (rawPredicate_value_bound _ i) (haRaw.trans ha)
  · intro i
    exact abs_pow_raise (compressionSlabRow_abs_le hB hD
      (decoderSlabCase code) (compressionRow code) (compressionSign code) i) hsmall
  · exact abs_pow_raise (compressionSlabLower_abs_le hB hD hR hE _) hsmall
  · exact abs_pow_raise (compressionSlabUpper_abs_le hB hD hR hE _) hsmall
  · exact abs_pow_raise (compressionSlabRadius_abs_le (d := d) (decoderSlabCover_bound code) hR)
      hsmall
  · have hb := predicateTargetNum_abs_lt n s 0 (by positivity : 0 < 2 ^ targetPrecision n s)
    exact hb.le.trans (by
      simpa only [decoderDenominator, abs_of_nonneg (Int.natCast_nonneg _)] using
        abs_pow_raise hD ha)
  · unfold decoderGridStep
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by change p + 3 ≤ e; omega)
  · intro i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have h := (fixedFieldValue_lt (ordinaryOffsetBits n p)
      (shortSeedOffsets n p (pairSnd code)) i).le
    have h' : ordinaryOffsetBits n p ≤ e := by unfold ordinaryOffsetBits; omega
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide) h')
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have h := (fixedFieldValue_lt (pivotOffsetBits n p)
      ((shortSeedOffsets n p (pairSnd code)).drop ((d - 1) * ordinaryOffsetBits n p)) 0).le
    have h' : pivotOffsetBits n p ≤ e := by unfold pivotOffsetBits; omega
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide) h')

/-- Every decoder exponent through the final row test fits the signed working width. -/
theorem decoder_fits {code : List Bool} {a : ℤ} {e : ℕ}
    (ha : |a| ≤ (2 : ℤ) ^ e) (he : e ≤ 40 * (decoderBaseBudget code + 1)) :
    Fits (decoderWorkingWidth code) a :=
  fits_of_abs_le_two_pow ha (by unfold decoderWorkingWidth; omega)

end Sandwich
