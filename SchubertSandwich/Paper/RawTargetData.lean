import SchubertSandwich.Paper.RawCoefficientFP
import SchubertSandwich.Paper.ParameterBounds

/-!
# Target and slot fields on the verifier wire

Target coordinates and the multiplicity slot are read directly from their fixed-width binary
fields. Their values are kept in binary; only their widths are expanded in unary.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming

attribute [local irreducible] inputDimension inputRank inputWordLength inputWordLabel
  inputOccurrenceCount tailWord tailOccurrenceOffset factorStreamLength firstWordQuery
  streamIsPhase streamIsAdjoint streamActive streamRadial streamAngular

/-- The exact target-center numerator selected by one raw seed field. -/
def rawTargetNumerator (z : List Bool) (i : ℕ) : ℤ :=
  predicateTargetNum (inputRank (verifierData z)) (inputAccuracy (verifierData z))
    (fixedFieldValue
      (targetCoordinateBits (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (verifierSeed z) i)

/-- The common denominator exponent is a polynomial-time unary quantity. -/
def rawPredicateDenominatorExponent (z : List Bool) : ℕ :=
  targetPrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)) +
    sourcePrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)) + 3

/-- Target field widths are polynomial-time unary quantities. -/
theorem targetCoordinateBits_unary {N S : List Bool → ℕ} (hN : UnaryFn N) (hS : UnaryFn S) :
    UnaryFn fun z => targetCoordinateBits (N z) (S z) :=
  (targetPrecision_unary hN hS).sub
    ((natClogTwo_unary ((UnaryFn.const 100).mul hN)).sub (UnaryFn.const 1))

/-- The exact denominator exponent is polynomial-time in unary. -/
theorem rawPredicateDenominatorExponent_unary : UnaryFn rawPredicateDenominatorExponent := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  exact ((targetPrecision_unary hn hs).add (sourcePrecision_unary hn hs)).add (UnaryFn.const 3)

/-- Raw target-coordinate integer outputs are polynomial-time at every adequate field width. -/
theorem rawTargetNumerator_wordFn {Y : List Bool → List Bool} {W I : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hI : UnaryFn I)
    (hwidth : ∀ z, targetCoordinateBits (inputRank (verifierData (Y z)))
      (inputAccuracy (verifierData (Y z))) ≤ W z) :
    WordFn W fun z => rawTargetNumerator (Y z) (I z) := by
  unfold rawTargetNumerator predicateTargetNum
  have hy := mem_FP_comp hY verifierInput_mem_FP
  have hn := inputRank_unary.comp hy
  have hs := inputAccuracy_unary.comp hy
  have hsource := sourcePrecision_unary hn hs
  have ha := targetPrecision_unary hn hs
  have hQ := ((ha.add hsource).add (UnaryFn.const 3)).sub
    (natClogTwo_unary ((UnaryFn.const 100).mul hn))
  have hleft := ((WordFn.const hW 1).mul_pow hQ).neg
  have hcenter := fixedFieldCenterNumerator_wordFn (targetCoordinateBits_unary hn hs) hW hI
    (mem_FP_comp (f := Y) (g := verifierSeed) hY verifierSeed_mem_FP) hwidth
  simpa only [Function.comp_apply, one_mul] using
    hleft.add (hcenter.mul_pow (hsource.add (UnaryFn.const 2)))

/-- Every total target-field query has magnitude below the common denominator. -/
theorem rawTargetNumerator_abs_lt (z : List Bool) (i : ℕ) :
    |rawTargetNumerator z i| <
      (predicateDenominator (inputRank (verifierData z))
        (inputAccuracy (verifierData z)) : ℤ) := by
  apply predicateTargetNum_abs_lt
  exact (fixedFieldValue_lt _ _ _).trans_le
    (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le _ _))

/-- Every raw target numerator fits once the denominator exponent has two signed guard bits. -/
theorem rawTargetNumerator_fits (z : List Bool) (i W : ℕ)
    (hW : rawPredicateDenominatorExponent z + 2 ≤ W) : Fits W (rawTargetNumerator z i) := by
  apply fits_of_abs_le_two_pow (E := rawPredicateDenominatorExponent z) _ hW
  simpa only [predicateDenominator, Nat.cast_pow, Nat.cast_ofNat,
    rawPredicateDenominatorExponent] using
    (rawTargetNumerator_abs_lt z i).le

/-- The finite target view uses these same integer outputs, without a second decoder. -/
theorem rawTargetNumerator_eq (z : List Bool)
    (i : Fin (coordinateDimension (inputRank (verifierData z)))) :
    rawTargetNumerator z i.val =
      predicateTargetNum (inputRank (verifierData z)) (inputAccuracy (verifierData z))
        ((targetIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
          (verifierSeed z)) i).val := rfl

/-- The common witness slot has a polynomial-time binary output. -/
theorem slotOfWitnessBits_wordFn {Y : List Bool → List Bool} {W : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W)
    (hwidth : ∀ z, slotBits (inputRank (verifierData (Y z))) ≤ W z) :
    WordFn W fun z => (slotOfWitnessBits (inputRank (verifierData (Y z)))
      (inputAccuracy (verifierData (Y z))) (verifierWitness (Y z)) : ℤ) := by
  unfold slotOfWitnessBits
  have hy := mem_FP_comp hY verifierInput_mem_FP
  have hn := inputRank_unary.comp hy
  have hs := inputAccuracy_unary.comp hy
  have hbits : (fun z => verifierWitness (Y z)) ∈ FP :=
    mem_FP_comp (f := Y) (g := verifierWitness) hY verifierWitness_mem_FP
  exact fixedFieldValue_wordFn (slotBits_unary hn) hW (UnaryFn.const 0)
    (drop_mem_FP hbits ((coordinateDimension_unary hn).mul (sourcePrecision_unary hn hs))) hwidth

end Sandwich
