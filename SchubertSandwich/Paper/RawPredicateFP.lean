import SchubertSandwich.Paper.RawMarkerFP
import SchubertSandwich.Paper.RawSlabFP

/-! # The lower and upper Boolean programs run in deterministic polynomial time -/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming

attribute [local irreducible] inputDimension inputRank inputWordLength inputWordLabel
  inputOccurrenceCount tailWord tailOccurrenceOffset factorStreamLength firstWordQuery
  streamIsPhase streamIsAdjoint streamActive streamRadial streamAngular

/-- The outer event dispatches between the two computed enclosure predicates. -/
theorem rawOuter_fpPred : FPPred fun z =>
    integerCubeOuter (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (rawCoefficientMatrix z) (fun i => rawTargetNumerator z i - rawCoefficientValue z i) :=
  (rawInverseGood_fpPred.and rawInverseOuter_fpPred).or
    (rawInverseGood_fpPred.not.and rawSlabOuter_fpPred)

/-- Every upper cube-slot test is polynomial-time on raw inputs. -/
theorem rawIntegerUpper_fpPred : FPPred fun z =>
    integerUpperAccept (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (rawCoefficientMatrix z) (rawCoefficientValue z) (rawCoefficientMarker z)
      (rawTargetNumerator z)
      (slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
        (verifierWitness z)) :=
  rawRetained_fpPred.and (rawOuter_fpPred.and (rawInverseGood_fpPred.not.or rawSlotZero_fpPred))

/-- Every lower cube-slot test is polynomial-time on raw inputs. -/
theorem rawIntegerLower_fpPred : FPPred fun z =>
    integerLowerAccept (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (rawCoefficientMatrix z) (rawCoefficientValue z) (rawCoefficientMarker z)
      (rawTargetNumerator z)
      (slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
        (verifierWitness z)) :=
  rawIntegerUpper_fpPred.and (rawInverseGood_fpPred.and rawInverseInner_fpPred)

/-- The exact raw upper acceptance predicate is polynomial-time on every wire. -/
theorem rawUpperAccept_fpPred : FPPred rawUpperAccept := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hone := (FPPred.eq hn (UnaryFn.const 1)).and canonicalWitness_fpPred
  have hmain := (FPPred.le (UnaryFn.const 2) hn).and
    (rawSlotGuard_fpPred.and rawIntegerUpper_fpPred)
  exact validVerifier_fpPred.and ((balancedCode_fpPred.comp verifierInput_mem_FP).and
    (hone.or hmain))

/-- The exact raw lower acceptance predicate is polynomial-time on every wire. -/
theorem rawLowerAccept_fpPred : FPPred rawLowerAccept := by
  have hn := inputRank_unary.comp verifierInput_mem_FP
  have hone := (FPPred.eq hn (UnaryFn.const 1)).and canonicalWitness_fpPred
  have hmain := (FPPred.le (UnaryFn.const 2) hn).and
    (rawSlotGuard_fpPred.and rawIntegerLower_fpPred)
  exact validVerifier_fpPred.and ((balancedCode_fpPred.comp verifierInput_mem_FP).and
    (hone.or hmain))

/-- The upper Boolean program belongs to FP on the prescribed paired encoding. -/
theorem rawUpper_mem_FP : (fun z => [rawUpper z]) ∈ FP := by
  classical
  exact rawUpperAccept_fpPred.flag_mem_FP

/-- The lower Boolean program belongs to FP on the prescribed paired encoding. -/
theorem rawLower_mem_FP : (fun z => [rawLower z]) ∈ FP := by
  classical
  exact rawLowerAccept_fpPred.flag_mem_FP

end Sandwich
