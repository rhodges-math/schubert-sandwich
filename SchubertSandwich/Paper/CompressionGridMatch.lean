import SchubertSandwich.Paper.CompressionGridRecovery

/-! # Agreement of the integer and rational seed decoders

Positive homogeneous scaling preserves the pivot interval. The nonpivot
coordinates agree before that interval is evaluated, so the last index also
agrees with the rational short-code round trip.
-/

namespace Sandwich

open Complexity CubeCovers

/-- The cleared decoder recovers exactly the indices of the rational slab decoder. -/
theorem decoderIndex_eq_shortGrid (code : List Bool)
    (hd : 0 < coordinateDimension (decoderRank code))
    (S : DiscrepancySlab ℚ (coordinateDimension (decoderRank code)))
    (f : Fin (coordinateDimension (decoderRank code)) → ℚ)
    (c : ℚ) (hc : 0 < c)
    (hp : S.pivot = (decoderIntSlab code hd).pivot)
    (hrow : ∀ i, ((decoderIntSlab code hd).row i : ℚ) = c * S.row i)
    (hlo : (decoderSlabLower code : ℚ) = c * (decoderDenominator code : ℚ) * S.lower)
    (hhi : (decoderSlabUpper code : ℚ) = c * (decoderDenominator code : ℚ) * S.upper)
    (hbox : (decoderSlabRadius code : ℚ) = (decoderDenominator code : ℚ) * S.radius)
    (hf : ∀ i, (rawCoefficientValue (compressionWire code) i.val : ℚ) /
      (decoderDenominator code : ℚ) = f i)
    (horder : S.lower ≤ S.upper) (hpivot : S.row S.pivot ≠ 0)
    (i : Fin (coordinateDimension (decoderRank code))) :
    decoderIndex code i.val =
      (shortGridIndices (decoderRank code) (decoderAccuracy code) S f (pairSnd code) i : ℤ) := by
  let n := decoderRank code
  let s := decoderAccuracy code
  let I := decoderIntSlab code hd
  let D := decoderDenominator code
  have hD : 0 < D := decoderDenominator_pos code
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  have hP : S.pivot.val = decoderPivot code :=
    (congrArg Fin.val hp).trans (decoderIntSlab_pivot code hd)
  have hrad : (decoderSlabRadius code : ℚ) / D = S.radius := by
    rw [hbox]
    change (D : ℚ) * S.radius / D = S.radius
    field_simp
  have ho := decoderOrdinaryIndex_eq code S f hP.symm hf hrad
  by_cases hi : i = S.pivot
  · subst i
    let x := fun j => indexedGridPoint (targetGridBase n s) (targetMesh n s)
      (shortGridOrdinary n s S f (pairSnd code) j)
    let F := fun j : Fin (coordinateDimension n) => rawCoefficientValue (compressionWire code) j.val
    let T := fun j : Fin (coordinateDimension n) =>
      decoderCoordinate code (decoderOrdinaryIndex code j.val)
    have hT : (fun j => (T j : ℚ) / D) = x := by
      funext j
      dsimp [T, x]
      rw [ho j, decoderCoordinate_fraction code j]
    have hF : (fun j => (F j : ℚ) / D) = f := funext hf
    have hslope : decoderSlabRow code S.pivot.val ≠ 0 := by
      have hNZ : (I.row S.pivot : ℚ) ≠ 0 := by rw [hrow]; exact mul_ne_zero hc.ne' hpivot
      exact_mod_cast hNZ
    have hord : decoderSlabLower code ≤ decoderSlabUpper code := by
      have h : (decoderSlabLower code : ℚ) ≤ decoderSlabUpper code := by
        rw [hlo, hhi]
        exact mul_le_mul_of_nonneg_left horder (mul_pos hc hDQ).le
      exact_mod_cast h
    have hEnd := compressionSlab_pivotLower_scaled I S D c hD hc hp hrow
      (by simpa only [I, decoderIntSlab_lower] using hlo)
      (by simpa only [I, decoderIntSlab_upper] using hhi) F T
    have hrest := decoderRowRest_eq_erase code hd
    dsimp only at hEnd hrest
    rw [hF, hT, ← hrest] at hEnd
    rw [← hp] at hEnd
    simp only [I, decoderIntSlab_row, decoderIntSlab_lower, decoderIntSlab_upper] at hEnd
    let step := decoderGridStep code
    have hstep : 0 < step := decoderGridStep_pos code
    have hstepI : (step.toNat : ℤ) = step := Int.toNat_of_nonneg hstep.le
    have hstepQ : (step.toNat : ℚ) = step := by exact_mod_cast hstepI
    have hceil := pivotGridCeil_eq (decoderGridBase code) (F S.pivot)
      (decoderSlabRow code S.pivot.val) (decoderSlabLower code) (decoderSlabUpper code)
      (decoderRowRest code) (step := step.toNat) (by omega) hslope hord
    rw [hstepI, hstepQ, ← hEnd] at hceil
    have hcStep : (step : ℚ) ≠ 0 := by exact_mod_cast hstep.ne'
    have hscale := firstGridIndex_div_scale (decoderGridBase code : ℚ) (step : ℚ)
      ((D : ℚ) * S.pivotLower f x) (D : ℚ) hcStep hDQ.ne'
    have hdiv : (D : ℚ) * S.pivotLower f x / D = S.pivotLower f x := by field_simp
    rw [decoderGridBase_fraction code S.pivot, decoderGridStep_fraction, hdiv] at hscale
    rw [decoderIndex, ite_eq_left hP, shortGridIndices, ite_eq_left rfl, Nat.cast_add]
    dsimp only
    rw [hceil, ← hscale]
  · have hv : i.val ≠ decoderPivot code := fun h => hi (Fin.ext (h.trans hP.symm))
    rw [decoderIndex, ite_eq_right hv, shortGridIndices, ite_eq_right hi]
    exact ho i

end Sandwich
