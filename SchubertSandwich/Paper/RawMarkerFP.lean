import SchubertSandwich.Paper.RawPredicates
import SchubertSandwich.Paper.RawInverseFP

/-!
# Marker and binary slot comparisons in polynomial time

Signed difference bounds justify each comparison at the common verifier
width. The slot is compared in binary with the proved coefficient cap.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming

attribute [local irreducible] inputDimension inputRank inputWordLength inputWordLabel
  inputOccurrenceCount tailWord tailOccurrenceOffset factorStreamLength firstWordQuery
  streamIsPhase streamIsAdjoint streamActive streamRadial streamAngular

private theorem marker_bound (z : List Bool) :
    |rawCoefficientMarker z| ≤ (2 : ℤ) ^ rawPredicateEntryBudget z :=
  (rawCoefficientMarker_abs_le z).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))

/-- The weak retained-marker cutoff is polynomial-time. -/
theorem rawRetained_fpPred : FPPred fun z =>
    integerCubeRetained (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (rawCoefficientMarker z) := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hs := inputAccuracy_unary.comp verifierInput_mem_FP
  have hm := rawCoefficientMarker_wordFn id_mem_FP rawPredicateWidth_unary
    rawPredicateWidth_ge_working
  have hq := predicateDenominator_wordFn hn hs rawPredicateWidth_unary
  apply FPPred.le_of_wordFn hm hq
  intro z
  have hQ := rawPredicate_scalar_bound z
    (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z))) le_rfl
  apply fits_of_abs_le_two_pow (abs_sub_le_two_pow (marker_bound z) hQ)
  have h := rawPredicateWidth_ge_comparisons z
  omega

private theorem slot_bound (z : List Bool) :
    |(slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (verifierWitness z) : ℤ)| ≤ (2 : ℤ) ^ slotBits (inputRank (verifierData z)) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (fixedFieldValue_lt (slotBits (inputRank (verifierData z)))
    ((verifierWitness z).drop (coordinateDimension (inputRank (verifierData z)) *
      sourcePrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)))) 0).le

private theorem slot_wordFn : WordFn rawPredicateWidth fun z =>
    (slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (verifierWitness z) : ℤ) :=
  slotOfWitnessBits_wordFn id_mem_FP rawPredicateWidth_unary (fun z => by
    have h := rawPredicateWidth_ge_comparisons z
    omega)

/-- The zero-slot guard is polynomial-time. -/
theorem rawSlotZero_fpPred : FPPred fun z =>
    slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (verifierWitness z) = 0 := by
  have h := FPPred.eq_of_wordFn slot_wordFn (WordFn.zero rawPredicateWidth_unary) (fun z => by
    rw [sub_zero]
    apply fits_of_abs_le_two_pow (slot_bound z)
    have h := rawPredicateWidth_ge_comparisons z
    omega)
  exact h.of_iff fun _ => Int.natCast_eq_zero

/-- The guarded coefficient-cap slot test is polynomial-time. -/
theorem rawSlotGuard_fpPred : FPPred fun z =>
    slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (verifierWitness z) < coefficientCap (inputRank (verifierData z)) := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hcap := coefficientCap_wordFn hn rawPredicateWidth_unary
  have hp := FPPred.lt_of_wordFn slot_wordFn hcap (fun z => by
    have hc : |(coefficientCap (inputRank (verifierData z)) : ℤ)| ≤
        (2 : ℤ) ^ slotBits (inputRank (verifierData z)) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast coefficientCap_le_two_pow_slotBits (inputRank (verifierData z))
    apply fits_of_abs_le_two_pow (abs_sub_le_two_pow (slot_bound z) hc)
    have h := rawPredicateWidth_ge_comparisons z
    omega)
  exact hp.of_iff fun _ => by
    constructor <;> intro h <;> exact_mod_cast h

end Sandwich
