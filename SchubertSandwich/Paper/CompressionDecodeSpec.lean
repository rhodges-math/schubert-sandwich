import SchubertSandwich.Paper.CompressionGridMatch
import SchubertSandwich.Paper.CompressionLastCorrect

/-! # Successful short-code decoding

The recovered indices give target grid centers in the certified slab. Therefore
all cleared validity comparisons hold and the binary output is the original seed.
-/

namespace Sandwich

open Complexity CubeCovers Encodings LinearProgramming Matrix

attribute [local irreducible] decoderRank decoderAccuracy decoderIntSlab compressionWire
  rawCoefficientValue decoderIndex decoderCoordinate decoderPivot decoderSlabRow

/-- A recovered grid point in the rational slab passes every cleared decoder check. -/
theorem validShortSeed_of_recovered (code : List Bool)
    (hd : 0 < coordinateDimension (decoderRank code))
    (S : DiscrepancySlab ℚ (coordinateDimension (decoderRank code)))
    (f : Fin (coordinateDimension (decoderRank code)) → ℚ)
    (t : TargetIndex (decoderRank code) (decoderAccuracy code))
    (c : ℚ) (hc : 0 < c)
    (hp : S.pivot = (decoderIntSlab code hd).pivot)
    (hrow : ∀ i, ((decoderIntSlab code hd).row i : ℚ) = c * S.row i)
    (hlo : (decoderSlabLower code : ℚ) = c * (decoderDenominator code : ℚ) * S.lower)
    (hhi : (decoderSlabUpper code : ℚ) = c * (decoderDenominator code : ℚ) * S.upper)
    (hbox : (decoderSlabRadius code : ℚ) = (decoderDenominator code : ℚ) * S.radius)
    (hf : ∀ i, (rawCoefficientValue (compressionWire code) i.val : ℚ) /
      (decoderDenominator code : ℚ) = f i)
    (hpivot : S.row S.pivot ≠ 0)
    (hn : 2 ≤ decoderRank code)
    (hx : NontrivialCode (compressionData code))
    (hrank : inputRank (compressionData code) = decoderRank code)
    (hlen : shortSeedBits (decoderRank code)
      (sourcePrecision (decoderRank code) (decoderAccuracy code)) ≤ (pairSnd code).length)
    (hunused : decoderSlabCase code = 1 ∨
      min (shortSeedRow (decoderRank code)
        (sourcePrecision (decoderRank code) (decoderAccuracy code)) (pairSnd code))
          (coordinateDimension (decoderRank code)) = 0 ∧
        shortSeedSign (decoderRank code)
          (sourcePrecision (decoderRank code) (decoderAccuracy code)) (pairSnd code) = false)
    (hselected : compressionRow code < coordinateDimension (decoderRank code))
    (hslot : slotOfWitnessBits (decoderRank code) (decoderAccuracy code)
      (shortSeedWitness (decoderRank code)
        (sourcePrecision (decoderRank code) (decoderAccuracy code)) (pairSnd code)) <
          coefficientCap (decoderRank code))
    (ht : targetCenter (decoderRank code) (decoderAccuracy code) t ∈ S.region f)
    (hi : ∀ i, decoderIndex code i.val = ((t i).val : ℤ)) : ValidShortSeed code := by
  let n := decoderRank code
  let s := decoderAccuracy code
  let I := decoderIntSlab code hd
  let D := decoderDenominator code
  let F := fun j : Fin (coordinateDimension n) => rawCoefficientValue (compressionWire code) j.val
  let T := fun j : Fin (coordinateDimension n) => decoderCoordinate code (decoderIndex code j.val)
  have hpv : S.pivot.val = decoderPivot code :=
    (congrArg Fin.val hp).trans (decoderIntSlab_pivot code hd)
  have hNZ : decoderSlabRow code (decoderPivot code) ≠ 0 := by
    have hcast : (I.row S.pivot : ℚ) ≠ 0 := by rw [hrow]; exact mul_ne_zero hc.ne' hpivot
    have h := (show I.row S.pivot ≠ 0 by exact_mod_cast hcast)
    rw [show I.row S.pivot = decoderSlabRow code S.pivot.val from decoderIntSlab_row code hd _,
      hpv] at h
    exact h
  have htarget : (fun j => (T j : ℚ) / D) = targetCenter n s t := by
    funext j
    dsimp only [T]
    rw [hi j, decoderCoordinate_fraction code j]
    exact (targetCenter_eq_indexed n s t j).symm
  have hint := compressionSlab_contains_iff_region I S D c (decoderDenominator_pos code)
    hc hrow (by simpa only [I, decoderIntSlab_lower] using hlo)
    (by simpa only [I, decoderIntSlab_upper] using hhi)
    (by simpa only [I, decoderIntSlab_radius] using hbox) f F T (fun j => (hf j).symm)
  rw [htarget] at hint
  have htests := hint.mpr ht
  have hvalue : decoderRowValue code = I.row ⬝ᵥ (T - F) := by
    simpa only [dotProduct, Pi.sub_apply] using decoderRowValue_eq_sum code hd
  have hlower : decoderSlabLower code ≤ decoderRowValue code := by
    rw [hvalue]
    simpa only [I, decoderIntSlab_lower] using htests.2.1
  have hupper : decoderRowValue code ≤ decoderSlabUpper code := by
    rw [hvalue]
    simpa only [I, decoderIntSlab_upper] using htests.2.2
  unfold ValidShortSeed
  dsimp only
  refine ⟨hn, hx, hrank, hlen, hunused, hselected, hNZ, ?_, hlower, hupper, hslot⟩
  · intro i hlt
    let j : Fin (coordinateDimension n) := ⟨i, hlt⟩
    have hindex : decoderIndex code i = ((t j).val : ℤ) := hi j
    have hnonnegative : 0 ≤ decoderIndex code i := by rw [hindex]; positivity
    have hbound : decoderIndex code i < (2 : ℤ) ^ targetCoordinateBits n s := by
      rw [hindex]
      exact_mod_cast (t j).isLt
    have hambient : |decoderCoordinate code (decoderIndex code i) -
        rawCoefficientValue (compressionWire code) i| ≤ decoderSlabRadius code := by
      simpa only [T, F, I, decoderIntSlab_radius] using htests.1 j
    exact ⟨hnonnegative, hbound,
      decoderIndex_le_last_of_tests code i hnonnegative hbound hambient hNZ hlower hupper,
      Or.inr hambient⟩

/-- Re-encoding a recovered target grid vector and witness produces their exact pair. -/
theorem discrepancyDecoder_eq_pair (code seed witness : List Bool)
    (hvalid : ValidShortSeed code)
    (hlen : seed.length = coordinateDimension (decoderRank code) *
      targetCoordinateBits (decoderRank code) (decoderAccuracy code))
    (hindex : ∀ i : Fin (coordinateDimension (decoderRank code)),
      decoderIndex code i.val =
        ((targetIndexOfBits (decoderRank code) (decoderAccuracy code) seed i).val : ℤ))
    (hwitness : shortSeedWitness (decoderRank code)
      (sourcePrecision (decoderRank code) (decoderAccuracy code)) (pairSnd code) = witness) :
    discrepancyDecoder code = pair seed witness := by
  classical
  let d := coordinateDimension (decoderRank code)
  let w := targetCoordinateBits (decoderRank code) (decoderAccuracy code)
  have hbits := fixedFieldsBits_fixedFields w d seed hlen
  unfold discrepancyDecoder
  rw [ite_eq_left hvalid, hwitness]
  apply congrArg (fun value => pair value witness)
  rw [← hbits]
  unfold vecStr fixedFieldsBits
  apply List.flatMap_congr
  intro i hi
  have hlt : i < d := List.mem_range.mp hi
  have hcode : decoderIndex code i = ((fixedFields w d seed ⟨i, hlt⟩).val : ℤ) :=
    hindex ⟨i, hlt⟩
  rw [dite_eq_left hlt, hcode, word_natCast]

end Sandwich
