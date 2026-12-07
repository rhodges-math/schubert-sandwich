import SchubertSandwich.Paper.StreamFactorValues
import SchubertSandwich.Paper.InputStreamProduct
import SchubertSandwich.RationalRotations.ThreeBlockProduct

/-! # The computed factor streams are the incidence products

Finite block positions determine the complete product order. The tail becomes the adjoint
word, the middle block gives the independent phases, and the reversed first-word block
becomes the prescribed increasing word product.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations

attribute [local irreducible] inputWords inputWordLength inputWordLabel inputOccurrenceCount
  inputDimension

/-- The second-target stream is exactly the prescribed first-word/phase/adjoint-word product. -/
theorem inputStreamProduct_second (z : List Bool) (h : ValidPermutationTriple z)
    (y : Fin (inputWords z h).dimension → ℝ) :
    inputStreamProduct false z h y =
      polarDiskWord (inputWords z h).first
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (firstOccurrenceEmbedding (inputWords z h)) (Sum.inl q)))
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (firstOccurrenceEmbedding (inputWords z h)) (Sum.inr q))) *
      phaseDiagonal (fun i => y (secondPhaseEmbedding (inputWords z h) i)) *
      star (polarDiskWord (inputWords z h).second
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (secondOccurrenceEmbedding (inputWords z h)) (Sum.inl q)))
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (secondOccurrenceEmbedding (inputWords z h)) (Sum.inr q)))) := by
  have hK : factorStreamLength false z =
      ((inputWords z h).second.length + inputDimension z) + (inputWords z h).first.length := by
    exact congrArg₂ Nat.add
      (congrArg (fun m => m + inputDimension z) (inputWords_second_length z h).symm)
      (inputWords_first_length z h).symm
  have hA (q : Fin (inputWords z h).second.length) :
      (secondStreamIndex z h q).val = q.val := secondStreamIndex_val z h q
  have hB (i : Fin (inputDimension z)) : (phaseStreamIndex false z i).val =
      (inputWords z h).second.length + i.val :=
    (phaseStreamIndex_val false z i).trans
      (congrArg (fun m => m + i.val) (inputWords_second_length z h).symm)
  have hC (q : Fin (inputWords z h).first.length) : (firstStreamIndex false z h q).val =
      (inputWords z h).second.length + inputDimension z +
        ((inputWords z h).first.length - 1 - q.val) := by
    exact (firstStreamIndex_val false z h q).trans (congrArg₂ Nat.add
      (congrArg (fun m => m + inputDimension z) (inputWords_second_length z h).symm)
      (congrArg (fun m => m - 1 - q.val) (inputWords_first_length z h).symm))
  have hprod := reverse_prod_three_embedded_blocks hK
    (fun k => inputStreamFactor false z h k y)
    (secondStreamIndex z h) (phaseStreamIndex false z) (firstStreamIndex false z h)
    hA hB hC
  dsimp only [Function.comp_def] at hprod
  simp_rw [inputStreamFactor_first, inputStreamFactor_phase, inputStreamFactor_second] at hprod
  rw [wordLocation_prod, phaseDiagonal_reverse_ofFn_prod, wordLocation_adjoint_prod] at hprod
  exact hprod

/-- The third-target stream is exactly the prescribed first-word/phase/adjoint-word product. -/
theorem inputStreamProduct_third (z : List Bool) (h : ValidPermutationTriple z)
    (y : Fin (inputWords z h).dimension → ℝ) :
    inputStreamProduct true z h y =
      polarDiskWord (inputWords z h).first
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (firstOccurrenceEmbedding (inputWords z h)) (Sum.inl q)))
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (firstOccurrenceEmbedding (inputWords z h)) (Sum.inr q))) *
      phaseDiagonal (fun i => y (thirdPhaseEmbedding (inputWords z h) i)) *
      star (polarDiskWord (inputWords z h).third
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (thirdOccurrenceEmbedding (inputWords z h)) (Sum.inl q)))
        (fun q => y (rotationCoordinateEmbedding (inputWords z h)
          (thirdOccurrenceEmbedding (inputWords z h)) (Sum.inr q)))) := by
  have hK : factorStreamLength true z =
      ((inputWords z h).third.length + inputDimension z) + (inputWords z h).first.length := by
    exact congrArg₂ Nat.add
      (congrArg (fun m => m + inputDimension z) (inputWords_third_length z h).symm)
      (inputWords_first_length z h).symm
  have hA (q : Fin (inputWords z h).third.length) :
      (thirdStreamIndex z h q).val = q.val := thirdStreamIndex_val z h q
  have hB (i : Fin (inputDimension z)) : (phaseStreamIndex true z i).val =
      (inputWords z h).third.length + i.val :=
    (phaseStreamIndex_val true z i).trans
      (congrArg (fun m => m + i.val) (inputWords_third_length z h).symm)
  have hC (q : Fin (inputWords z h).first.length) : (firstStreamIndex true z h q).val =
      (inputWords z h).third.length + inputDimension z +
        ((inputWords z h).first.length - 1 - q.val) := by
    exact (firstStreamIndex_val true z h q).trans (congrArg₂ Nat.add
      (congrArg (fun m => m + inputDimension z) (inputWords_third_length z h).symm)
      (congrArg (fun m => m - 1 - q.val) (inputWords_first_length z h).symm))
  have hprod := reverse_prod_three_embedded_blocks hK
    (fun k => inputStreamFactor true z h k y)
    (thirdStreamIndex z h) (phaseStreamIndex true z) (firstStreamIndex true z h)
    hA hB hC
  dsimp only [Function.comp_def] at hprod
  simp_rw [inputStreamFactor_first, inputStreamFactor_phase, inputStreamFactor_third] at hprod
  rw [wordLocation_prod, phaseDiagonal_reverse_ofFn_prod, wordLocation_adjoint_prod] at hprod
  exact hprod

/-- Left framing the two computed streams gives the sole compact incidence map. -/
theorem incidenceMap_eq_inputStreamProducts (z : List Bool) (h : ValidPermutationTriple z)
    (ρ : Matrix (Fin (inputDimension z)) (Fin (inputDimension z)) ℂ)
    (y : Fin (inputWords z h).dimension → ℝ) :
    incidenceMap ρ (inputWords z h) y =
      (ρ * inputStreamProduct false z h y, ρ * inputStreamProduct true z h y) := by
  rw [inputStreamProduct_second, inputStreamProduct_third]
  unfold incidenceMap frameIncidence
  simp only [mul_assoc]
  rfl

end Sandwich
