import SchubertSandwich.Paper.StreamPositions

/-! # Matrix values in the three stream blocks

The computed stream selects exactly the existing canonical word and phase factors,
with the prescribed adjoint on its tail. No extra factor data are provided as input.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations

attribute [local irreducible] inputWords inputWordLength inputWordLabel inputOccurrenceCount
  inputDimension

/-- The second-word stream entries are the adjoints of the second-word factors. -/
theorem inputStreamFactor_second (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).second.length) (y : Fin (inputWords z h).dimension → ℝ) :
    inputStreamFactor false z h (secondStreamIndex z h q) y =
      star ((wordLocation (inputWords z h).second
        (rotationCoordinateEmbedding (inputWords z h)
          (secondOccurrenceEmbedding (inputWords z h))) q).matrix false y) := by
  unfold inputStreamFactor
  rw [inputStreamLocation_second, streamIsAdjoint_second, RotationLocation.matrix_true_eq_star]

/-- The third-word stream entries are the adjoints of the third-word factors. -/
theorem inputStreamFactor_third (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).third.length) (y : Fin (inputWords z h).dimension → ℝ) :
    inputStreamFactor true z h (thirdStreamIndex z h q) y =
      star ((wordLocation (inputWords z h).third
        (rotationCoordinateEmbedding (inputWords z h)
          (thirdOccurrenceEmbedding (inputWords z h))) q).matrix false y) := by
  unfold inputStreamFactor
  rw [inputStreamLocation_third, streamIsAdjoint_third, RotationLocation.matrix_true_eq_star]

/-- The initial stream entries are exactly the independent terminal phase matrices. -/
theorem inputStreamFactor_phase (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (i : Fin (inputDimension z)) (y : Fin (inputWords z h).dimension → ℝ) :
    inputStreamFactor third z h (phaseStreamIndex third z i) y =
      phaseDiagonal (Pi.single i (y (if third then thirdPhaseEmbedding (inputWords z h) i
        else secondPhaseEmbedding (inputWords z h) i))) := by
  unfold inputStreamFactor
  rw [inputStreamLocation_phase, streamIsAdjoint_phase, RotationLocation.matrix_phase_false]

/-- The last stream block gives the first-word factors in reverse index order. -/
theorem inputStreamFactor_first (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).first.length) (y : Fin (inputWords z h).dimension → ℝ) :
    inputStreamFactor third z h (firstStreamIndex third z h q) y =
      (wordLocation (inputWords z h).first
        (rotationCoordinateEmbedding (inputWords z h)
          (firstOccurrenceEmbedding (inputWords z h))) q).matrix false y := by
  unfold inputStreamFactor
  rw [inputStreamLocation_first, streamIsAdjoint_first]

end Sandwich
