import SchubertSandwich.Paper.CompressionDecodePacked
import SchubertSandwich.Paper.CompressionInputReconstruction
import SchubertSandwich.Paper.CompressionSelectorCorrect
import SchubertSandwich.Paper.CompressionWitness

/-! # Uniform descriptions of all discrepant seed-witness pairs

The description records the parsed permutations and the complete witness before its
slab offsets. Only the narrow case stores a row and sign. The other rows are recomputed
from the recorded source cube, and their unused fields are zero.
-/

noncomputable section

namespace Sandwich

open Complexity CubeCovers Encodings LinearProgramming

attribute [local irreducible] rawCoefficientMatrix rawCoefficientValue rawCoefficientData
  decoderIndex compressionCoverageSlab inputPermutation inputDimension inputRank

/-- Every discrepancy pair is recovered from one uniform description, with any ignored suffix. -/
theorem discrepancyDecoder_hits_wire (z : List Bool) (hz : ValidVerifier z)
    (hy : NontrivialCode (verifierData z))
    (hupper : rawUpper z = true) (hlower : rawLower z = false) (padding : List Bool) :
    ∃ description : List Bool,
      description.length = shortSeedBits (inputRank (verifierData z))
        (sourcePrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z))) ∧
      discrepancyDecoder (descriptionCode (inputRank (verifierData z))
        (inputAccuracy (verifierData z)) (description ++ padding)) =
        pair (verifierSeed z) (verifierWitness z) := by
  classical
  let y := verifierData z
  let n := inputRank y
  let s := inputAccuracy y
  let d := coordinateDimension n
  let p := sourcePrecision n s
  let data := rawCoefficientData z
  let seed := verifierSeed z
  let witness := verifierWitness z
  let t := targetIndexOfBits n s seed
  let permutations := fun word => inputPermutation word (inputTriple y) hy.1.1.2.1
  let header := fixedPermutationBits permutations
  let cube := witness.take (d * p)
  let slot := fixedField (slotBits n) (witness.drop (d * p)) 0
  have hn : 2 ≤ n := hy.2
  have hseed : seed.length = d * targetCoordinateBits n s :=
    hz.2.1.trans (rawSeedLength_of_nontrivial hy)
  have hwitness : witness.length = d * p + slotBits n :=
    hz.2.2.trans (rawWitnessLength_of_nontrivial hy)
  have hprefix : d * p ≤ witness.length := by omega
  have hcube : cube.length = d * p := by
    rw [List.length_take, min_eq_left hprefix]
  have hheader : header.length = permutationFieldBits n := by
    simpa only [header, permutationFieldBits, n, inputRank] using
      length_fixedPermutationBits permutations
  obtain ⟨hselected, pivot, hcert⟩ :=
    compressionSelector_qualifies z hz hy hupper hlower
  let row : Fin d := ⟨compressionSelectorRow z, hselected⟩
  let negative := compressionSelectorNegative z
  let storedRow : Fin (2 ^ Nat.clog 2 d) :=
    if compressionSelectorTag z = 1 then
      ⟨row.val, row.isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ else 0
  let S := compressionCoverageSlab n s data row negative pivot
  let short := packShortGrid n s S data.value t header cube slot storedRow negative
  let code := descriptionCode n s (short ++ padding)
  have hshortLength : short.length = shortSeedBits n p :=
    length_packShortGrid n s S data.value t header cube slot storedRow negative hheader hcube
  refine ⟨short, hshortLength, ?_⟩
  change discrepancyDecoder code = pair seed witness
  have hnr : decoderRank code = n := decoderRank_descriptionCode _ _ _
  have hsr : decoderAccuracy code = s := decoderAccuracy_descriptionCode _ _ _
  have hright : pairSnd code = short ++ padding := pairSnd_pair _ _
  have hfields := fields_packShortSeed n p header cube slot storedRow negative
    (gridOrdinaryField n s S data.value t) (gridPivotField n s S data.value t)
    hheader hcube padding
  change shortSeedCube n p (short ++ padding) = cube ∧
    shortSeedRow n p (short ++ padding) = storedRow.val ∧
    shortSeedSign n p (short ++ padding) = negative ∧ _ at hfields
  have hdata : compressionData code = y := by
    let suffix := cube ++ fixedFieldsBits (slotBits n) 1 (fun _ => slot) ++
      [negative] ++ fixedFieldsBits (Nat.clog 2 d) 1 (fun _ => storedRow) ++
      fixedFieldsBits (ordinaryOffsetBits n p) (d - 1) (gridOrdinaryField n s S data.value t) ++
      fixedFieldsBits (pivotOffsetBits n p) 1 (fun _ => gridPivotField n s S data.value t) ++
      padding
    have hpacked : short ++ padding = header ++ suffix := by
      simp only [short, packShortGrid, packShortSeed, suffix, d, p, List.append_assoc]
    change compressionData (descriptionCode n s (short ++ padding)) = y
    rw [hpacked]
    exact compressionData_descriptionCode_of_valid hy.1.1 suffix
  have hwire : compressionWire code = verifierCode y [] cube := by
    unfold compressionWire
    rw [hnr, hsr, hdata, hright]
    change verifierCode y [] (shortSeedCube n p (short ++ padding)) = _
    rw [hfields.1]
  have hcoeff := rawCoefficient_take_cube y seed witness hprefix
  have hcanonical : verifierCode y seed witness = z := hz.1.symm
  dsimp only at hcoeff
  rw [hcanonical] at hcoeff
  have hm : rawCoefficientMatrix (compressionWire code) = rawCoefficientMatrix z := by
    rw [hwire]
    exact hcoeff.1
  have hv : rawCoefficientValue (compressionWire code) = rawCoefficientValue z := by
    rw [hwire]
    exact hcoeff.2.1
  have hcase : decoderSlabCase code = compressionSelectorTag z := by
    unfold decoderSlabCase compressionSelectorTag decoderDenominator decoderRadiusNum
    rw [hm, hnr, hsr]
  have hrow : compressionRow code = row.val := by
    unfold compressionRow
    rw [hcase, hnr, hsr, hright]
    by_cases hsmall : compressionSelectorTag z = 1
    · rw [ite_eq_left hsmall, hfields.2.1]
      simp only [storedRow, ite_eq_left hsmall]
      exact min_eq_left row.isLt.le
    · rw [ite_eq_right hsmall]
      by_cases hlarge : compressionSelectorTag z = 2
      · rw [ite_eq_left hlarge, hm, decoderDenominator, hnr, hsr]
        exact (compressionSelectorRow_of_large z hlarge).symm
      · rw [ite_eq_right hlarge]
        have hbad : compressionSelectorTag z = 0 := by
          have := compressionSelectorTag_le_two z
          omega
        exact (compressionSelectorRow_of_bad z hbad).symm
  have hnegative : compressionSign code = negative := by
    unfold compressionSign
    rw [hcase]
    by_cases hsmall : compressionSelectorTag z = 1
    · rw [ite_eq_left hsmall, hnr, hsr, hright, hfields.2.2.1]
    · rw [ite_eq_right hsmall]
      exact (compressionSelectorNegative_of_not_small z hsmall).symm
  have hunused : decoderSlabCase code = 1 ∨
      min (shortSeedRow n p (pairSnd code)) d = 0 ∧
        shortSeedSign n p (pairSnd code) = false := by
    by_cases hsmall : compressionSelectorTag z = 1
    · exact Or.inl (hcase.trans hsmall)
    · right
      rw [hright, hfields.2.1, hfields.2.2.1]
      constructor
      · simp only [storedRow, ite_eq_right hsmall, Fin.val_zero, Nat.zero_min]
      · exact compressionSelectorNegative_of_not_small z hsmall
  have hfullWitness : cube ++ fixedFieldsBits (slotBits n) 1 (fun _ => slot) = witness :=
    witness_eq_cube_append_slot n p witness hwitness
  have hlength : shortSeedBits n p ≤ (pairSnd code).length := by
    rw [hright, List.length_append, hshortLength]
    omega
  obtain ⟨hslot, _⟩ := (rawUpper_event_iff z hz hy).mp hupper
  apply (discrepancyDecoder_of_packed code seed witness n s hnr.symm hsr.symm hn data row
    pivot negative header cube padding slot storedRow ?_ ?_ hcert (hdata ▸ hy) (by rw [hdata])
    hlength hunused hseed hheader hcube hfullWitness hslot
    hrow hnegative hright).2
  · intro i j
    rw [hm]
    unfold data rawCoefficientData
    rfl
  · intro i
    rw [hv]
    unfold data rawCoefficientData
    rfl

/-- Each discrepancy has a description of the exact length of the decoder's domain. -/
theorem discrepancyDecoder_hits_exact (z : List Bool) (hz : ValidVerifier z)
    (hy : NontrivialCode (verifierData z))
    (hupper : rawUpper z = true) (hlower : rawLower z = false) :
    let n := inputRank (verifierData z)
    let s := inputAccuracy (verifierData z)
    ∃ description : List Bool, description.length = seedLength n s - s ∧
      discrepancyDecoder (descriptionCode n s description) =
        pair (verifierSeed z) (verifierWitness z) := by
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  let short := shortSeedBits n (sourcePrecision n s)
  let full := seedLength n s - s
  let padding := List.replicate (full - short) false
  have hn : 0 < n := by have := hy.2; omega
  obtain ⟨core, hlength, hdecode⟩ := discrepancyDecoder_hits_wire z hz hy hupper hlower padding
  have hfit : short ≤ full := by
    have hsaving := shortSeedBits_saving hn s
    dsimp only [short, full]
    omega
  refine ⟨core ++ padding, ?_, hdecode⟩
  change (core ++ padding).length = full
  rw [List.length_append, hlength, List.length_replicate, Nat.add_sub_of_le hfit]

/-- Every bad seed has a preimage of the exact arity of the accuracy-one circuit. -/
theorem compressionCircuit_hits_bad_seed (x seed witness : List Bool)
    (hx : NontrivialCode (compressionContext x))
    (hseed : seed.length = rawSeedLength (compressionContext x))
    (hwitness : witness.length = rawWitnessLength (compressionContext x))
    (hupper : rawUpper (verifierCode (compressionContext x) seed witness) = true)
    (hlower : rawLower (verifierCode (compressionContext x) seed witness) = false) :
    ∃ short : List Bool, short.length = compressionArity x ∧
      compressionCircuit (pair x short) = seed := by
  let y := compressionContext x
  let padding := List.replicate (compressionArity x - compressedSeedLength x) false
  have hz := validVerifier_code y seed witness hseed hwitness
  have hy : NontrivialCode (verifierData (verifierCode y seed witness)) := by
    simpa only [verifierInput_verifierCode] using hx
  obtain ⟨short, hlen, hdecode⟩ :=
    discrepancyDecoder_hits_wire _ hz hy hupper hlower padding
  simp only [verifierInput_verifierCode, verifierSeed_verifierCode,
    verifierWitness_verifierCode] at hlen hdecode
  have hshort : short.length = compressedSeedLength x := hlen
  refine ⟨short ++ padding, ?_, ?_⟩
  · rw [List.length_append, hshort, List.length_replicate]
    exact Nat.add_sub_of_le (compressedSeedLength_le_arity hx)
  · unfold compressionCircuit
    simp only [pairFst_pair, pairSnd_pair]
    have hcondition :
        NontrivialCode (compressionContext (pairFst (pair x (short ++ padding)))) := by
      simpa only [pairFst_pair] using hx
    rw [ite_eq_left hcondition]
    have hs : inputAccuracy y = 1 := compressionContext_accuracy x
    rw [hs] at hdecode
    rw [seedMap, hdecode, pairFst_pair]

end Sandwich
