import SchubertSandwich.Paper.CompressionGridCodec
import SchubertSandwich.Paper.CompressionDecoder

/-! # Clearing the denominator in grid decoding

The first center, spacing, and all fitted values have one common denominator.
The decoder uses numerator coordinates for both quotients and comparisons.
-/

namespace Sandwich

open Complexity

/-- Dividing the first center numerator by the common denominator gives the rational grid base. -/
theorem decoderGridBase_fraction (code : List Bool)
    (j : Fin (coordinateDimension (decoderRank code))) :
    (decoderGridBase code : ℚ) / (decoderDenominator code : ℚ) =
      targetGridBase (decoderRank code) (decoderAccuracy code) := by
  let n := decoderRank code
  let s := decoderAccuracy code
  have h := targetCenter_eq_predicate_fraction n s (fun _ => 0) j
  change targetCenter n s (fun _ => 0) j =
    (predicateTargetNum n s 0 : ℚ) / (predicateDenominator n s : ℚ) at h
  change (predicateTargetNum n s 0 : ℚ) / ((predicateDenominator n s : ℤ) : ℚ) =
    targetGridBase n s
  rw [Int.cast_natCast, ← h, targetCenter, targetGridBase]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add]
  ring

/-- The exact spacing numerator is always positive. -/
theorem decoderGridStep_pos (code : List Bool) : 0 < decoderGridStep code := by
  unfold decoderGridStep
  positivity

/-- Dividing the spacing numerator by the common denominator gives the target mesh. -/
theorem decoderGridStep_fraction (code : List Bool) :
    (decoderGridStep code : ℚ) / (decoderDenominator code : ℚ) =
      targetMesh (decoderRank code) (decoderAccuracy code) := by
  unfold decoderGridStep decoderDenominator targetMesh predicateDenominator
  push_cast
  rw [show targetPrecision (decoderRank code) (decoderAccuracy code) +
        sourcePrecision (decoderRank code) (decoderAccuracy code) + 3 =
      targetPrecision (decoderRank code) (decoderAccuracy code) +
        (sourcePrecision (decoderRank code) (decoderAccuracy code) + 3) by omega, pow_add]
  field_simp
  simp only [pow_add]
  ring

/-- The common positive denominator used for these grid comparisons. -/
theorem decoderDenominator_pos (code : List Bool) : 0 < decoderDenominator code := by
  unfold decoderDenominator
  exact_mod_cast predicateDenominator_pos (decoderRank code) (decoderAccuracy code)

/-- A cleared coordinate corresponds exactly to the grid point at its natural index. -/
theorem decoderCoordinate_fraction (code : List Bool)
    (j : Fin (coordinateDimension (decoderRank code))) (index : ℕ) :
    (decoderCoordinate code (index : ℤ) : ℚ) / (decoderDenominator code : ℚ) =
      indexedGridPoint (targetGridBase (decoderRank code) (decoderAccuracy code))
        (targetMesh (decoderRank code) (decoderAccuracy code)) index := by
  unfold decoderCoordinate indexedGridPoint
  push_cast
  rw [add_div, decoderGridBase_fraction code j, mul_comm (decoderGridStep code : ℚ), mul_div_assoc,
    decoderGridStep_fraction]

/-- Clearing a common positive coordinate denominator preserves the first grid index. -/
theorem gridCeilQuotient_scaled (lower base step denominator : ℤ)
    (hstep : 0 < step) (hden : 0 < denominator) :
    gridCeilQuotient (lower - base) step =
      (firstGridIndex ((base : ℚ) / denominator) ((step : ℚ) / denominator)
        ((lower : ℚ) / denominator) : ℤ) := by
  have hn : (step.toNat : ℤ) = step := Int.toNat_of_nonneg hstep.le
  have hp : 0 < step.toNat := by omega
  have hrat : (step.toNat : ℚ) = (step : ℚ) := by exact_mod_cast hn
  have hs : (step : ℚ) ≠ 0 := by exact_mod_cast hstep.ne'
  have hd : (denominator : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  have heq := gridCeilQuotient_eq (a := lower - base) hp
  rw [hn] at heq
  rw [heq, firstGridIndex, hrat]
  have h : ((lower - base : ℤ) : ℚ) / (step : ℚ) =
      ((lower : ℚ) / denominator - (base : ℚ) / denominator) /
        ((step : ℚ) / denominator) := by
    push_cast
    field_simp
  rw [h]

/-- Scaling the base, spacing and endpoint by the same denominator preserves the index. -/
theorem firstGridIndex_div_scale (base step lower scale : ℚ)
    (hstep : step ≠ 0) (hscale : scale ≠ 0) :
    firstGridIndex (base / scale) (step / scale) (lower / scale) =
      firstGridIndex base step lower := by
  unfold firstGridIndex
  congr 1
  field_simp

/-- The integer nonpivot quotient computes the rational codec's nonpivot index. -/
theorem decoderOrdinaryIndex_eq (code : List Bool)
    (S : CubeCovers.DiscrepancySlab ℚ (coordinateDimension (decoderRank code)))
    (f : Fin (coordinateDimension (decoderRank code)) → ℚ)
    (hp : decoderPivot code = S.pivot.val)
    (hf : ∀ i, (rawCoefficientValue (compressionWire code) i.val : ℚ) /
      (decoderDenominator code : ℚ) = f i)
    (hr : (decoderSlabRadius code : ℚ) / (decoderDenominator code : ℚ) = S.radius)
    (i : Fin (coordinateDimension (decoderRank code))) :
    decoderOrdinaryIndex code i.val =
      (shortGridOrdinary (decoderRank code) (decoderAccuracy code) S f (pairSnd code) i : ℤ) := by
  have hlow : ((rawCoefficientValue (compressionWire code) i.val -
        decoderSlabRadius code : ℤ) : ℚ) / (decoderDenominator code : ℚ) = f i - S.radius := by
    rw [Int.cast_sub, sub_div, hf i, hr]
  unfold decoderOrdinaryIndex shortGridOrdinary
  dsimp only
  rw [gridCeilQuotient_scaled _ _ _ _ (decoderGridStep_pos code) (decoderDenominator_pos code),
    decoderGridBase_fraction code i, decoderGridStep_fraction, hlow, hp, Nat.cast_add]

end Sandwich
