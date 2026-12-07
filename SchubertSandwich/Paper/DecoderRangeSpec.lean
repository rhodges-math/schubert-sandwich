import SchubertSandwich.Paper.DiscrepancyEncoding

/-! # The uniform description decoder and its range

The description fields determine one cube, a deterministic signed row, and target-grid
indices. Ceiling and floor bounds validate the indices; invalid descriptions return a
fixed pair. Every discrepancy pair of the prescribed rank has a description.
-/

namespace Sandwich

open Complexity LinearProgramming
open scoped Classical

/-- Fixed fields and signed grid rounding define a polynomial-time decoder covering all pairs. -/
theorem decoderRange_spec :
  (∀ n p, permutationFieldBits n = 3 * n * Nat.clog 2 (n + 1) ∧
    ordinaryOffsetBits n p = 2 * p + compressionOverhead n ∧
    pivotOffsetBits n p = (3 * p + 1) / 2 + compressionOverhead n) ∧
  (∀ n p (permutations cube : List Bool) (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (negative : Bool)
    (others : Fin (coordinateDimension n - 1) → Fin (2 ^ ordinaryOffsetBits n p))
    (pivot : Fin (2 ^ pivotOffsetBits n p)),
    packShortSeed n p permutations cube slot row negative others pivot =
      permutations ++ cube ++ Encodings.fixedFieldsBits (slotBits n) 1 (fun _ => slot) ++
        [negative] ++
          Encodings.fixedFieldsBits (Nat.clog 2 (coordinateDimension n)) 1 (fun _ => row) ++
          Encodings.fixedFieldsBits (ordinaryOffsetBits n p) (coordinateDimension n - 1) others ++
            Encodings.fixedFieldsBits (pivotOffsetBits n p) 1 (fun _ => pivot)) ∧
  (∀ code : List Bool,
    let n := decoderRank code
    let s := decoderAccuracy code
    let p := sourcePrecision n s
    let d := coordinateDimension n
    let D := decoderDenominator code
    compressionRow code =
      (if decoderSlabCase code = 1 then min (shortSeedRow n p (pairSnd code)) d
       else if decoderSlabCase code = 2 then
        argmaxIdx (safeInverseRowSum (rawCoefficientMatrix (compressionWire code)) d D) d
       else 0) ∧
    compressionSign code =
      (if decoderSlabCase code = 1 then shortSeedSign n p (pairSnd code) else false) ∧
    (ValidShortSeed code → decoderSlabCase code = 1 ∨
      min (shortSeedRow n p (pairSnd code)) d = 0 ∧
        shortSeedSign n p (pairSnd code) = false) ∧
    (∀ i : ℕ,
      decoderOrdinaryIndex code i =
        gridCeilQuotient (rawCoefficientValue (compressionWire code) i -
          decoderSlabRadius code - decoderGridBase code) (decoderGridStep code) +
          shortSeedOrdinary n p (pairSnd code) (nonpivotOrdinal (decoderPivot code) i) ∧
      decoderIndex code i =
        (if i = decoderPivot code then
          gridCeilQuotient
            (pivotGridNumerator (decoderGridBase code)
              (rawCoefficientValue (compressionWire code) i) (decoderSlabRow code i)
              (decoderSlabLower code) (decoderSlabUpper code) (decoderRowRest code))
            (pivotGridDenominator (decoderGridStep code) (decoderSlabRow code i)) +
              shortSeedPivot n p (pairSnd code)
         else decoderOrdinaryIndex code i) ∧
      decoderLastIndex code i =
        (if i = decoderPivot code then
          gridLastQuotient
            (pivotGridNumerator (decoderGridBase code)
              (rawCoefficientValue (compressionWire code) i) (decoderSlabRow code i)
              (decoderSlabUpper code) (decoderSlabLower code) (decoderRowRest code))
            (pivotGridDenominator (decoderGridStep code) (decoderSlabRow code i))
            ((2 : ℤ) ^ targetCoordinateBits n s - 1)
         else gridLastQuotient
          (rawCoefficientValue (compressionWire code) i + decoderSlabRadius code -
            decoderGridBase code) (decoderGridStep code)
          ((2 : ℤ) ^ targetCoordinateBits n s - 1))) ∧
    discrepancyDecoder code =
      (if ValidShortSeed code then
        pair (vecStr (targetCoordinateBits n s) (decoderIndex code) d)
          (shortSeedWitness n p (pairSnd code))
       else pair (List.replicate (seedLength n s) false)
        (List.replicate (witnessLength n s) false))) ∧
  discrepancyDecoder ∈ FP ∧
  ∀ n s : ℕ, 2 ≤ n → 1 ≤ s →
    ∀ input seed witness : List Bool, NontrivialCode input →
      inputRank input = n → inputAccuracy input = s →
      seed.length = seedLength n s → witness.length = witnessLength n s →
      rawUpper (verifierCode input seed witness) = true →
      rawLower (verifierCode input seed witness) = false →
      ∃ description : List Bool,
        description.length = seedLength n s - s ∧
          discrepancyDecoder (descriptionCode n s description) = pair seed witness := by
  refine ⟨?_, ?_, ?_, discrepancyDecoder_mem_FP, ?_⟩
  · intro n p
    exact ⟨rfl, rfl, rfl⟩
  · intro n p permutations cube slot row negative others pivot
    rfl
  · intro code
    refine ⟨rfl, rfl, ?_, ?_, rfl⟩
    · intro hvalid
      exact hvalid.2.2.2.2.1
    · intro i
      exact ⟨rfl, rfl, rfl⟩
  · intro n s hn hs
    exact (discrepancyEncoding_spec.2.1 n s hn hs).2.2

end Sandwich
