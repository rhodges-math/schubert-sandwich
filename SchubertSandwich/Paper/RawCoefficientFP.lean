import SchubertSandwich.Paper.RawCoefficientData

/-!
# Uniform polynomial-time coefficient outputs on raw verifier inputs

All source, component and target queries are computed internally. The one working-width
bound covers both parsed streams and their binary source-center fields.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming DyadicEvaluation

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  tailWord tailOccurrenceOffset factorStreamLength firstWordQuery streamIsPhase streamIsAdjoint
  streamActive streamRadial streamAngular

/-- A common working width for both scalar streams and the source fields. -/
def rawCoefficientWorkingWidth (z : List Bool) : ℕ :=
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  inputStreamTotalWidth false (inputTriple (verifierData z)) (evaluationPrecision n s)
      (sourcePrecision n s + 1) +
    inputStreamTotalWidth true (inputTriple (verifierData z)) (evaluationPrecision n s)
      (sourcePrecision n s + 1) + sourcePrecision n s + 4

/-- The common scalar computation width is polynomial-time in unary. -/
theorem rawCoefficientWorkingWidth_unary : UnaryFn rawCoefficientWorkingWidth := by
  have hy := verifierInput_mem_FP
  have hz := mem_FP_comp hy inputTriple_mem_FP
  have hn := inputRank_unary.comp hy
  have hs := inputAccuracy_unary.comp hy
  have hsource := sourcePrecision_unary hn hs
  have ha := evaluationPrecision_unary hn hs
  exact (((inputStreamTotalWidth_unary false ha (hsource.add (UnaryFn.const 1)) hz).add
    (inputStreamTotalWidth_unary true ha (hsource.add (UnaryFn.const 1)) hz)).add hsource).add
      (UnaryFn.const 4)

/-- Every natural scalar query remains polynomial-time under an encoded context. -/
theorem rawEntryNumerator_wordFn (imag third : Bool)
    {Y : List Bool → List Bool} {W C I J : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hwidth : ∀ z, rawCoefficientWorkingWidth (Y z) ≤ W z) :
    WordFn W fun z => rawEntryNumerator imag third (Y z) (C z) (I z) (J z) := by
  have hy := mem_FP_comp hY verifierInput_mem_FP
  have hz := mem_FP_comp hy inputTriple_mem_FP
  have hs := inputAccuracy_unary.comp hy
  apply sourceCenterEntryNumerator_wordFn imag third hs hW hC hI hJ hz
    (mem_FP_comp hY verifierWitness_mem_FP)
  · intro z
    have h := hwidth z
    dsimp only [rawCoefficientWorkingWidth] at h
    exact (by omega : sourcePrecision (inputRank (verifierData (Y z)))
      (inputAccuracy (verifierData (Y z))) ≤ W z)
  · intro z
    have h := hwidth z
    change inputStreamTotalWidth third (inputTriple (verifierData (Y z)))
      (evaluationPrecision (inputRank (verifierData (Y z))) (inputAccuracy (verifierData (Y z))))
      (sourcePrecision (inputRank (verifierData (Y z))) (inputAccuracy (verifierData (Y z))) + 1)
        ≤ W z
    cases third <;> dsimp only [rawCoefficientWorkingWidth] at h <;> omega

/-- Target-coordinate integer arithmetic is polynomial-time for every natural component/row. -/
theorem rawTargetCoefficientNumerator_wordFn
    {Y : List Bool → List Bool} {W C R : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hC : UnaryFn C) (hR : UnaryFn R)
    (hwidth : ∀ z, rawCoefficientWorkingWidth (Y z) ≤ W z) :
    WordFn W fun z => rawTargetCoefficientNumerator (Y z) (C z) (R z) := by
  have hn := inputRank_unary.comp (mem_FP_comp hY verifierInput_mem_FP)
  exact integerTargetNumerator_wordFn
    (N := fun z => inputRank (verifierData (Y z)))
    (Re := fun z b => rawEntryNumerator false b (Y z) (C z))
    (Im := fun z b => rawEntryNumerator true b (Y z) (C z)) hW hn hR
    (fun b _ _ hI hJ => rawEntryNumerator_wordFn false b hY hW hC hI hJ hwidth)
    (fun b _ _ hI hJ => rawEntryNumerator_wordFn true b hY hW hC hI hJ hwidth)

/-- The exact common-denominator rescale exponent is polynomial-time in unary. -/
theorem rawCoefficientScaleExponent_unary : UnaryFn rawCoefficientScaleExponent := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  exact ((sourcePrecision_unary hn hs).sub (coordinateDimension_unary hn)).sub (UnaryFn.const 3)

/-- Every common-denominator value coefficient is a polynomial-time binary word. -/
theorem rawCoefficientValue_wordFn {Y : List Bool → List Bool} {W R : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hR : UnaryFn R)
    (hwidth : ∀ z, rawCoefficientWorkingWidth (Y z) ≤ W z) :
    WordFn W fun z => rawCoefficientValue (Y z) (R z) := by
  unfold rawCoefficientValue
  have hscale := (WordFn.const hW 2).pow (rawCoefficientScaleExponent_unary.comp hY)
  exact hscale.mul (rawTargetCoefficientNumerator_wordFn hY hW (UnaryFn.const 0) hR hwidth)

/-- Every common-denominator Jacobian coefficient is a polynomial-time binary word. -/
theorem rawCoefficientMatrix_wordFn {Y : List Bool → List Bool} {W R C : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hR : UnaryFn R) (hC : UnaryFn C)
    (hwidth : ∀ z, rawCoefficientWorkingWidth (Y z) ≤ W z) :
    WordFn W fun z => rawCoefficientMatrix (Y z) (R z) (C z) := by
  unfold rawCoefficientMatrix
  have hscale := (WordFn.const hW 2).pow (rawCoefficientScaleExponent_unary.comp hY)
  exact hscale.mul
    (rawTargetCoefficientNumerator_wordFn hY hW (hC.add (UnaryFn.const 1)) hR hwidth)

/-- The common-denominator marker is a polynomial-time binary word. -/
theorem rawCoefficientMarker_wordFn {Y : List Bool → List Bool} {W : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W)
    (hwidth : ∀ z, rawCoefficientWorkingWidth (Y z) ≤ W z) :
    WordFn W fun z => rawCoefficientMarker (Y z) := by
  unfold rawCoefficientMarker
  have hy := mem_FP_comp hY verifierInput_mem_FP
  have hn := inputRank_unary.comp hy
  have ha := evaluationPrecision_unary hn (inputAccuracy_unary.comp hy)
  have hctx := mem_FP_comp pairFst_mem_FP hY
  have hwidth' (y : List Bool) : rawCoefficientWorkingWidth (Y (pairFst y)) ≤ W (pairFst y) :=
    hwidth (pairFst y)
  have hmarker := integerTraceMarkerNumerator_wordFn
    (N := fun z => inputRank (verifierData (Y z)))
    (A := fun z => evaluationPrecision (inputRank (verifierData (Y z)))
      (inputAccuracy (verifierData (Y z))))
    (Re := fun z third i j => rawEntryNumerator false third (Y z) 0 i j) hW hn ha
    (rawEntryNumerator_wordFn false false hctx (hW.comp pairFst_mem_FP) (UnaryFn.const 0)
      UnaryFn.idx UnaryFn.idx hwidth')
    (rawEntryNumerator_wordFn false true hctx (hW.comp pairFst_mem_FP) (UnaryFn.const 0)
      UnaryFn.idx UnaryFn.idx hwidth')
  exact ((WordFn.const hW 2).pow (rawCoefficientScaleExponent_unary.comp hY)).mul hmarker

end Sandwich
