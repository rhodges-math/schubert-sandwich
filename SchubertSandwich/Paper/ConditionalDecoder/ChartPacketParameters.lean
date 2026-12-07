import SchubertSandwich.Paper.ConditionalDecoder.ChartPhysicalInputs
import SchubertSandwich.Paper.ConditionalDecoder.TargetAdviceReaders

/-! # Exact decoded chart and finite occurrence parameters -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence Schubert.FinPermutation

/-- Use the validated input and the prescribed semicircle record as the compiler source. -/
def chartSourcePacket (z : List Bool) (c : TargetChart (inputDimension z)) : List Bool :=
  pair z c.code

/-- The packed rank is the true rank of the source triple. -/
theorem chartPacketRank_source (z : List Bool) (c : TargetChart (inputDimension z)) :
    chartPacketRank (chartSourcePacket z c) = inputDimension z := by
  simp [chartPacketRank, chartSourcePacket]

/-- The free-count field uses the same finite chart convention. -/
theorem chartPacketFreeCount_source (z : List Bool) (c : TargetChart (inputDimension z)) :
    chartPacketFreeCount (chartSourcePacket z c) = c.freeCount := by
  unfold chartPacketFreeCount chartSourcePacket chartPacketFace TargetChart.freeCount
    TargetChart.code
  simp only [pairSnd_pair, pairFst_pair, chartPacketRank]
  cases c.face <;> simp

/-- The raw radial argument sends a fixed coordinate to its precise endpoint template. -/
theorem chartPacketRadius_source (z : List Bool) (c : TargetChart (inputDimension z))
    (i : Fin (2 * (inputDimension z * inputDimension z))) :
    chartPacketRadius (chartSourcePacket z c) i.val =
      chartRadialWords c.freeCount (c.face.map (fun f => (f.1.val.val, f.2))) i.val := by
  unfold chartPacketRadius chartPacketFace
  rw [chartPacketFreeCount_source]
  simp only [chartSourcePacket, pairSnd_pair, TargetChart.code]
  cases c.face with
  | none => rfl
  | some f =>
    obtain ⟨i, upper⟩ := f
    simp [Nat.fromBitsLE_bits]

/-- Materializing one phase reads the same sign and skipped-coordinate position. -/
theorem chartPacketAngle_source (z : List Bool) (c : TargetChart (inputDimension z))
    (i : Fin (2 * (inputDimension z * inputDimension z))) :
    chartPacketAngle (chartSourcePacket z c) i.val =
      chartAngularWords c.freeCount (c.face.map (fun f => f.1.val.val)) i.val (c.negative i) := by
  unfold chartPacketAngle chartPacketFace
  rw [chartPacketFreeCount_source]
  simp only [chartSourcePacket, pairSnd_pair, TargetChart.code_negative]
  simp only [TargetChart.code, pairSnd_pair]
  cases c.face with
  | none => rfl
  | some f =>
    obtain ⟨i, upper⟩ := f
    simp [Nat.fromBitsLE_bits]

/-- The paper's degree condition fixes the sum of the physical word lengths. -/
theorem chartInputWordLength_sum (z : List Bool) (h : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) :
    inputWordLength 0 z + (inputWordLength 1 z + inputWordLength 2 z) =
      inputDimension z * (inputDimension z - 1) := by
  have compatible := (inputIsBalanced_iff z h).mp balanced
  have size := schubertWords_size (inputPermutation 0 z h) (inputPermutation 1 z h)
    (inputPermutation 2 z h) compatible
  rw [inputWordLength_eq 0 z h, inputWordLength_eq 1 z h, inputWordLength_eq 2 z h,
    inputWordPermutation_first z h, inputWordPermutation_second z h, inputWordPermutation_third z h]
  simpa only [schubertWords, IncidenceWords.size, canonicalReducedWord_length] using size

/-- Every physical occurrence lies in the radial part, before the angular addresses. -/
theorem chartPacketOccurrence_lt (z : List Bool) (h : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z))
    (word : Fin 3) (i : Fin (inputWordLength word z)) :
    chartPacketWordOffset word (chartSourcePacket z c) + i.val < inputDimension z *
      (inputDimension z - 1) := by
  have hs := chartInputWordLength_sum z h balanced
  have hi := i.isLt
  fin_cases word <;> simp [chartPacketWordOffset, chartSourcePacket] at * <;> omega

end Sandwich
