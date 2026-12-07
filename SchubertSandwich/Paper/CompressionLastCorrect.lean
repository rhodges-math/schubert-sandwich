import SchubertSandwich.Paper.CompressionDecoder

/-! # Correctness of the decoder's last grid indices

The ordinary box upper bound and the two signed row bounds imply the corresponding
floor bounds. The target radix supplies the final cap in both cases.
-/

namespace Sandwich

open LinearProgramming

/-- A recovered point satisfying the box and slab tests lies before the computed last index. -/
theorem decoderIndex_le_last_of_tests (code : List Bool) (i : ℕ)
    (hindex : 0 ≤ decoderIndex code i)
    (hcap : decoderIndex code i <
      (2 : ℤ) ^ targetCoordinateBits (decoderRank code) (decoderAccuracy code))
    (hbox : |decoderCoordinate code (decoderIndex code i) -
      rawCoefficientValue (compressionWire code) i| ≤ decoderSlabRadius code)
    (hpivot : decoderSlabRow code (decoderPivot code) ≠ 0)
    (hlower : decoderSlabLower code ≤ decoderRowValue code)
    (hupper : decoderRowValue code ≤ decoderSlabUpper code) :
    decoderIndex code i ≤ decoderLastIndex code i := by
  have hstep : 0 < decoderGridStep code := by unfold decoderGridStep; positivity
  unfold decoderLastIndex
  dsimp only
  by_cases hi : i = decoderPivot code
  · rw [ite_eq_left hi]
    have hden : 0 < pivotGridDenominator (decoderGridStep code) (decoderSlabRow code i) := by
      unfold pivotGridDenominator
      exact mul_pos hstep (abs_pos.mpr (hi ▸ hpivot))
    apply (le_gridLastQuotient_iff _ _ _ hden _ hindex).mpr
    constructor
    · omega
    · subst i
      unfold pivotGridNumerator pivotGridDenominator
      by_cases hnegative : decoderSlabRow code (decoderPivot code) < 0
      · rw [ite_eq_left hnegative, abs_of_neg hnegative]
        unfold decoderRowValue decoderCoordinate at hlower
        nlinarith only [hlower]
      · rw [ite_eq_right hnegative, abs_of_nonneg (le_of_not_gt hnegative)]
        unfold decoderRowValue decoderCoordinate at hupper
        nlinarith only [hupper]
  · rw [ite_eq_right hi]
    apply (le_gridLastQuotient_iff _ _ _ hstep _ hindex).mpr
    constructor
    · omega
    · have hu := (le_abs_self _).trans hbox
      unfold decoderCoordinate at hu
      nlinarith only [hu]

end Sandwich
