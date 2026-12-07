import SchubertSandwich.Paper.CompressionFieldFP
import SchubertSandwich.Paper.CompressionDescription
import SchubertSandwich.Paper.RawCoefficientData

/-! # Reading one cube from a short seed code

The description supplies the permutations and the source-index prefix. The decoder
can evaluate that cube before reconstructing its target seed.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- A verifier context with the short code's cube and an empty target field. -/
def compressionWire (z : List Bool) : List Bool :=
  let n := decoderRank z
  let p := sourcePrecision n (decoderAccuracy z)
  verifierCode (compressionData z) [] (shortSeedCube n p (pairSnd z))

/-- The wire reads the original triple and the short code's prefix in polynomial time. -/
theorem compressionWire_mem_FP : compressionWire ∈ FP := by
  exact mem_FP_pair compressionData_mem_FP (mem_FP_pair (constFn_mem_FP [])
    (shortSeedCube_mem_FP decoderRank_unary
      (sourcePrecision_unary decoderRank_unary decoderAccuracy_unary) pairSnd_mem_FP))

/-- Removing all fields beyond the cube prefix leaves the source index unchanged. -/
theorem sourceIndexOfBits_take (n s : ℕ) (bits : List Bool)
    (hbits : coordinateDimension n * sourcePrecision n s ≤ bits.length) :
    sourceIndexOfBits n s (bits.take (coordinateDimension n * sourcePrecision n s)) =
      sourceIndexOfBits n s bits := by
  let k := coordinateDimension n * sourcePrecision n s
  have hlen : (bits.take k).length = k := by
    rw [List.length_take, min_eq_left hbits]
  unfold sourceIndexOfBits
  exact Eq.symm (by
    simpa only [List.take_append_drop] using
      fixedFields_append (sourcePrecision n s) (coordinateDimension n) (bits.take k)
        (bits.drop k) hlen)

/-- The coefficient numerators ignore the target and the slot after a complete cube prefix. -/
theorem rawCoefficient_take_cube (y seed witness : List Bool)
    (hbits : coordinateDimension (inputRank y) * sourcePrecision (inputRank y) (inputAccuracy y) ≤
      witness.length) :
    let w := witness.take
      (coordinateDimension (inputRank y) * sourcePrecision (inputRank y) (inputAccuracy y))
    let before := verifierCode y seed witness
    let after := verifierCode y [] w
    rawCoefficientMatrix after = rawCoefficientMatrix before ∧
      rawCoefficientValue after = rawCoefficientValue before ∧
      rawCoefficientMarker after = rawCoefficientMarker before := by
  let before := verifierCode y seed witness
  let after := verifierCode y []
    (witness.take (coordinateDimension (inputRank y) * sourcePrecision (inputRank y)
      (inputAccuracy y)))
  have hsource := sourceIndexOfBits_take (inputRank y) (inputAccuracy y) witness hbits
  have hdata₁ : verifierData before = y := verifierInput_verifierCode _ _ _
  have hdata₂ : verifierData after = y := verifierInput_verifierCode _ _ _
  have hw₁ : verifierWitness before = witness := verifierWitness_verifierCode _ _ _
  have hw₂ : verifierWitness after = witness.take
      (coordinateDimension (inputRank y) * sourcePrecision (inputRank y) (inputAccuracy y)) :=
    verifierWitness_verifierCode _ _ _
  have hscale : rawCoefficientScaleExponent after = rawCoefficientScaleExponent before := by
    simp only [rawCoefficientScaleExponent, hdata₁, hdata₂]
  have hentry (imag third : Bool) : rawEntryNumerator imag third after =
      rawEntryNumerator imag third before := by
    funext component row col
    unfold rawEntryNumerator
    rw [hdata₂, hdata₁, hw₂, hw₁, hsource]
  have htarget (component row : ℕ) : rawTargetCoefficientNumerator after component row =
      rawTargetCoefficientNumerator before component row := by
    simp only [rawTargetCoefficientNumerator, hdata₁, hdata₂, hentry]
  change rawCoefficientMatrix after = rawCoefficientMatrix before ∧
    rawCoefficientValue after = rawCoefficientValue before ∧
    rawCoefficientMarker after = rawCoefficientMarker before
  refine ⟨?_, ?_, ?_⟩
  · funext row col
    simp only [rawCoefficientMatrix, hscale, htarget]
  · funext row
    simp only [rawCoefficientValue, hscale, htarget]
  · simp only [rawCoefficientMarker, hscale, hdata₁, hdata₂, hentry]

end Sandwich
