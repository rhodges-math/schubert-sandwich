import SchubertSandwich.Paper.RawPredicates
import SchubertSandwich.Paper.IntegerCubePredicates

/-! # Raw verifier acceptance and geometric events

The integer outputs interpret exactly the existing source-center record. At
rank at least two, the wire guards and target-coordinate fractions
therefore identify both Boolean predicates with the guarded events.
-/

namespace Sandwich

open Encodings CubeCovers

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  sourceCenterCoefficientData rawCoefficientMatrix rawCoefficientValue rawCoefficientMarker
  rawTargetNumerator sourceIndexOfBits targetIndexOfBits slotOfWitnessBits

/-- At the main input branch, raw upper acceptance is the exact guarded geometric event. -/
theorem rawUpper_event_iff (z : List Bool) (hz : ValidVerifier z)
    (hy : NontrivialCode (verifierData z)) :
    rawUpper z = true ↔
      ∃ hslot : slotOfWitnessBits (inputRank (verifierData z))
          (inputAccuracy (verifierData z)) (verifierWitness z) <
            coefficientCap (inputRank (verifierData z)),
        (fun i => (targetCenter (inputRank (verifierData z))
          (inputAccuracy (verifierData z))
          (targetIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
            (verifierSeed z)) i : ℝ)) ∈
          upperEvent (sourceCenterCoefficientData (inputTriple (verifierData z))
            (inputAccuracy (verifierData z)))
            (sourceIndexOfBits (inputRank (verifierData z))
              (inputAccuracy (verifierData z)) (verifierWitness z),
              ⟨slotOfWitnessBits (inputRank (verifierData z))
                (inputAccuracy (verifierData z)) (verifierWitness z), hslot⟩) := by
  rw [rawUpper_eq_true]
  have hone : ¬inputRank (verifierData z) = 1 := by have := hy.2; omega
  simp only [rawUpperAccept, hz, hy.1, hy.2, hone, false_and, false_or, true_and]
  have hevent (hslot : slotOfWitnessBits (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) (verifierWitness z) <
        coefficientCap (inputRank (verifierData z))) :=
    mem_upperEvent_target_iff_integer (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) (rawCoefficientMatrix z) (rawCoefficientValue z)
      (rawCoefficientMarker z)
      (sourceCenterCoefficientData (inputTriple (verifierData z))
        (inputAccuracy (verifierData z)))
      (sourceIndexOfBits (inputRank (verifierData z))
        (inputAccuracy (verifierData z)) (verifierWitness z),
        ⟨slotOfWitnessBits (inputRank (verifierData z))
          (inputAccuracy (verifierData z)) (verifierWitness z), hslot⟩)
      (show sourceCenterCoefficientData (inputTriple (verifierData z))
          (inputAccuracy (verifierData z))
          (sourceIndexOfBits (inputRank (verifierData z))
            (inputAccuracy (verifierData z)) (verifierWitness z)) = rawCoefficientData z from
        (rawCoefficientData_eq_sourceCenter z).symm)
      (targetIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
        (verifierSeed z))
      (rawTargetNumerator z) (fun i => rawTargetNumerator_eq z i)
  constructor
  · rintro ⟨hslot, haccept⟩
    exact ⟨hslot, (hevent hslot).mpr haccept⟩
  · rintro ⟨hslot, htarget⟩
    exact ⟨hslot, (hevent hslot).mp htarget⟩

/-- At the main input branch, raw lower acceptance is the exact guarded geometric event. -/
theorem rawLower_event_iff (z : List Bool) (hz : ValidVerifier z)
    (hy : NontrivialCode (verifierData z)) :
    rawLower z = true ↔
      ∃ hslot : slotOfWitnessBits (inputRank (verifierData z))
          (inputAccuracy (verifierData z)) (verifierWitness z) <
            coefficientCap (inputRank (verifierData z)),
        (fun i => (targetCenter (inputRank (verifierData z))
          (inputAccuracy (verifierData z))
          (targetIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
            (verifierSeed z)) i : ℝ)) ∈
          lowerEvent (sourceCenterCoefficientData (inputTriple (verifierData z))
            (inputAccuracy (verifierData z)))
            (sourceIndexOfBits (inputRank (verifierData z))
              (inputAccuracy (verifierData z)) (verifierWitness z),
              ⟨slotOfWitnessBits (inputRank (verifierData z))
                (inputAccuracy (verifierData z)) (verifierWitness z), hslot⟩) := by
  rw [rawLower_eq_true]
  have hone : ¬inputRank (verifierData z) = 1 := by have := hy.2; omega
  simp only [rawLowerAccept, hz, hy.1, hy.2, hone, false_and, false_or, true_and]
  have hevent (hslot : slotOfWitnessBits (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) (verifierWitness z) <
        coefficientCap (inputRank (verifierData z))) :=
    mem_lowerEvent_target_iff_integer (inputRank (verifierData z))
      (inputAccuracy (verifierData z)) (rawCoefficientMatrix z) (rawCoefficientValue z)
      (rawCoefficientMarker z)
      (sourceCenterCoefficientData (inputTriple (verifierData z))
        (inputAccuracy (verifierData z)))
      (sourceIndexOfBits (inputRank (verifierData z))
        (inputAccuracy (verifierData z)) (verifierWitness z),
        ⟨slotOfWitnessBits (inputRank (verifierData z))
          (inputAccuracy (verifierData z)) (verifierWitness z), hslot⟩)
      (show sourceCenterCoefficientData (inputTriple (verifierData z))
          (inputAccuracy (verifierData z))
          (sourceIndexOfBits (inputRank (verifierData z))
            (inputAccuracy (verifierData z)) (verifierWitness z)) = rawCoefficientData z from
        (rawCoefficientData_eq_sourceCenter z).symm)
      (targetIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
        (verifierSeed z))
      (rawTargetNumerator z) (fun i => rawTargetNumerator_eq z i)
  constructor
  · rintro ⟨hslot, haccept⟩
    exact ⟨hslot, (hevent hslot).mpr haccept⟩
  · rintro ⟨hslot, htarget⟩
    exact ⟨hslot, (hevent hslot).mp htarget⟩

end Sandwich
