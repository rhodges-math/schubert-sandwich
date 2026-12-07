import SchubertSandwich.Paper.CompressionDecodeSlab
import SchubertSandwich.Paper.CompressionDecodeSpec
import SchubertSandwich.Paper.CompressionCoverage

/-! # Decoding a certified packed seed

The geometric round trip gives the target indices. Positive homogeneous scaling
identifies these indices and the slab tests with the executable integer decoder.
-/

namespace Sandwich

open Complexity CubeCovers Encodings

/-- A packed certificate recovers the target indices and the complete seed-witness pair. -/
theorem discrepancyDecoder_of_packed (code seed witness : List Bool) (n s : ℕ)
    (hncode : n = decoderRank code) (hscode : s = decoderAccuracy code) (hn : 2 ≤ n)
    (data : RationalAffineData (coordinateDimension n))
    (row pivot : Fin (coordinateDimension n)) (negative : Bool)
    (permutations cube padding : List Bool) (slot : Fin (2 ^ slotBits n))
    (storedRow : Fin (2 ^ Nat.clog 2 (coordinateDimension n)))
    (hB : ∀ i j, data.linear i j =
      (rawCoefficientMatrix (compressionWire code) i.val j.val : ℚ) /
        (predicateDenominator n s : ℚ))
    (hf : ∀ i, (rawCoefficientValue (compressionWire code) i.val : ℚ) /
      (predicateDenominator n s : ℚ) = data.value i)
    (hcert : CompressionCoverageCertificate n s data
      (targetCenter n s (targetIndexOfBits n s seed)) row negative pivot)
    (hx : NontrivialCode (compressionData code))
    (hrank : inputRank (compressionData code) = n)
    (hlen : shortSeedBits n (sourcePrecision n s) ≤ (pairSnd code).length)
    (hunused : decoderSlabCase code = 1 ∨
      min (shortSeedRow n (sourcePrecision n s) (pairSnd code)) (coordinateDimension n) = 0 ∧
        shortSeedSign n (sourcePrecision n s) (pairSnd code) = false)
    (hseed : seed.length = coordinateDimension n * targetCoordinateBits n s)
    (hpermutations : permutations.length = permutationFieldBits n)
    (hcube : cube.length = coordinateDimension n * sourcePrecision n s)
    (hwitness : cube ++ fixedFieldsBits (slotBits n) 1 (fun _ => slot) = witness)
    (hslot : slotOfWitnessBits n s witness < coefficientCap n)
    (hrow : compressionRow code = row.val) (hnegative : compressionSign code = negative)
    (hshort : pairSnd code = packShortGrid n s
      (compressionCoverageSlab n s data row negative pivot)
      data.value (targetIndexOfBits n s seed) permutations cube slot storedRow negative ++
        padding) :
    (∀ i : Fin (coordinateDimension n), decoderIndex code i.val =
      ((targetIndexOfBits n s seed i).val : ℤ)) ∧
      discrepancyDecoder code = pair seed witness := by
  subst n
  subst s
  let n := decoderRank code
  let s := decoderAccuracy code
  let S := compressionCoverageSlab n s data row negative pivot
  let t := targetIndexOfBits n s seed
  let hd := coordinateDimension_pos (by omega : 0 < n)
  have hNZ : S.row S.pivot ≠ 0 := by
    rw [show S.pivot = pivot from compressionCoverageSlab_pivot n s data row negative pivot]
    exact hcert.nonzero
  have hscale := decoderSlab_matches code (by omega) data row pivot negative
    hrow hnegative hB hcert.first
  obtain ⟨c, hc, hp, hroweq, hlo, hhi, hrad⟩ := hscale
  have hindex (i : Fin (coordinateDimension n)) : decoderIndex code i.val = ((t i).val : ℤ) := by
    have h := decoderIndex_eq_shortGrid code hd S data.value c hc hp hroweq hlo hhi hrad
      hf hcert.ordered hNZ i
    rw [hshort] at h
    rw [shortGridIndices_pack (by omega) s S data.value t permutations cube slot storedRow
      negative hpermutations hcube hcert.ordered
      hNZ hcert.member hcert.radius hcert.width padding i] at h
    exact h
  have hselected : compressionRow code < coordinateDimension n := hrow ▸ row.isLt
  have hread : shortSeedWitness n (sourcePrecision n s) (pairSnd code) = witness := by
    rw [hshort]
    exact (shortSeedWitness_packShortSeed n (sourcePrecision n s) permutations cube slot
      storedRow negative _ _ hpermutations hcube padding).trans hwitness
  have hvalid := validShortSeed_of_recovered code hd S data.value t c hc hp hroweq hlo hhi hrad
    hf hNZ hn hx hrank hlen hunused hselected (by rw [hread]; exact hslot) hcert.member hindex
  exact ⟨hindex, discrepancyDecoder_eq_pair code seed witness hvalid hseed hindex hread⟩

end Sandwich
