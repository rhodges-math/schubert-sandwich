import SchubertSandwich.Paper.WordLocations

/-!
# Matching stream positions with canonical source embeddings

Independent phases, forward tail positions and reverse first-word positions refer to exactly
the same occurrence indices as the sole compact-incidence producer.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations

-- Use the proved metadata equations when comparing parsed source indices.
attribute [local irreducible] inputWords inputWordLength inputWordLabel inputOccurrenceCount
  inputDimension

/-- Position of a second-word occurrence in the second-target stream. -/
def secondStreamIndex (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).second.length) : Fin (factorStreamLength false z) :=
  ⟨q.val, by
    have hq : q.val < inputWordLength 1 z := by
      rw [← inputWords_second_length z h]
      exact q.isLt
    change q.val < inputWordLength 1 z + inputDimension z + inputWordLength 0 z
    omega⟩

/-- Position of a third-word occurrence in the third-target stream. -/
def thirdStreamIndex (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).third.length) : Fin (factorStreamLength true z) :=
  ⟨q.val, by
    have hq : q.val < inputWordLength 2 z := by
      rw [← inputWords_third_length z h]
      exact q.isLt
    change q.val < inputWordLength 2 z + inputDimension z + inputWordLength 0 z
    omega⟩

/-- Position of an independent phase between the two word blocks of either target stream. -/
def phaseStreamIndex (third : Bool) (z : List Bool) (i : Fin (inputDimension z)) :
    Fin (factorStreamLength third z) :=
  ⟨inputWordLength (tailWord third) z + i.val, by
    have hi := i.isLt
    unfold factorStreamLength
    omega⟩

/-- Position of a first-word occurrence, reversed within the final stream block. -/
def firstStreamIndex (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).first.length) : Fin (factorStreamLength third z) :=
  Fin.natAdd (inputWordLength (tailWord third) z + inputDimension z)
    (Fin.rev (Fin.cast (inputWords_first_length z h) q))

/-- Second-word factors occupy the initial stream block in occurrence order. -/
theorem secondStreamIndex_val (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).second.length) :
    (secondStreamIndex z h q).val = q.val := rfl

/-- Third-word factors occupy the initial stream block in occurrence order. -/
theorem thirdStreamIndex_val (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).third.length) :
    (thirdStreamIndex z h q).val = q.val := rfl

private theorem secondWordInput_metadata (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).second.length) :
    let location := wordLocation (inputWords z h).second
      (rotationCoordinateEmbedding (inputWords z h)
        (secondOccurrenceEmbedding (inputWords z h))) q
    location.isPhase = false ∧ location.active = inputWordLabel 1 q.val z ∧
      location.radial = inputWordLength 0 z + q.val ∧
        location.angular = inputOccurrenceCount z + (inputWordLength 0 z + q.val) := by
  have hl := wordRotationLocation_metadata (inputWords z h) (inputWords z h).second
    (secondOccurrenceEmbedding (inputWords z h)) q
  have ho : (secondOccurrenceEmbedding (inputWords z h) q).val = inputWordLength 0 z + q.val :=
    (secondOccurrenceEmbedding_val (inputWords z h) q).trans
      (congrArg (fun m => m + q.val) (inputWords_first_length z h))
  exact ⟨hl.1, hl.2.1.trans (inputWords_second_get_val z h q).symm, hl.2.2.1.trans ho,
    hl.2.2.2.trans (congrArg₂ Nat.add (inputOccurrenceCount_eq_size z h).symm ho)⟩

/-- A computed second-word factor selects its canonical occurrence and source coordinates. -/
theorem inputStreamLocation_second (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).second.length) :
    inputStreamLocation false z h (secondStreamIndex z h q) =
      wordLocation (inputWords z h).second
        (rotationCoordinateEmbedding (inputWords z h)
          (secondOccurrenceEmbedding (inputWords z h))) q := by
  have hq : q.val < inputWordLength 1 z := by
    rw [← inputWords_second_length z h]
    exact q.isLt
  have hm := streamMetadata_tail false z hq
  have hi := secondStreamIndex_val z h q
  have hl := secondWordInput_metadata z h q
  generalize hlocation : wordLocation (inputWords z h).second
    (rotationCoordinateEmbedding (inputWords z h)
      (secondOccurrenceEmbedding (inputWords z h))) q = location at hl ⊢
  have hoffset : tailOccurrenceOffset false z = inputWordLength 0 z := rfl
  have hr := hm.2.2.2.1.trans (congrArg (fun m => m + q.val) hoffset)
  have hθ := hm.2.2.2.2.trans
    (congrArg (fun m => inputOccurrenceCount z + (m + q.val)) hoffset)
  apply RotationLocation.ext
  · exact (inputStreamLocation_isPhase false z h (secondStreamIndex z h q)).trans
      ((congrArg (streamIsPhase false z) hi).trans (hm.1.trans hl.1.symm))
  · exact (inputStreamLocation_active false z h (secondStreamIndex z h q)).trans
      ((congrArg (streamActive false z) hi).trans
        (hm.2.2.1.trans hl.2.1.symm))
  · exact (inputStreamLocation_radial false z h (secondStreamIndex z h q)).trans
      ((congrArg (streamRadial false z) hi).trans (hr.trans hl.2.2.1.symm))
  · exact (inputStreamLocation_angular false z h (secondStreamIndex z h q)).trans
      ((congrArg (streamAngular false z) hi).trans (hθ.trans hl.2.2.2.symm))

/-- A computed third-word factor selects its canonical occurrence and source coordinates. -/
theorem inputStreamLocation_third (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).third.length) :
    inputStreamLocation true z h (thirdStreamIndex z h q) =
      wordLocation (inputWords z h).third
        (rotationCoordinateEmbedding (inputWords z h)
          (thirdOccurrenceEmbedding (inputWords z h))) q := by
  have hq : q.val < inputWordLength 2 z := by
    rw [← inputWords_third_length z h]
    exact q.isLt
  have hm := streamMetadata_tail true z hq
  have hi := thirdStreamIndex_val z h q
  have hl := wordRotationLocation_metadata (inputWords z h) (inputWords z h).third
    (thirdOccurrenceEmbedding (inputWords z h)) q
  generalize hlocation : wordLocation (inputWords z h).third
    (rotationCoordinateEmbedding (inputWords z h)
      (thirdOccurrenceEmbedding (inputWords z h))) q = location at hl ⊢
  have ho : (thirdOccurrenceEmbedding (inputWords z h) q).val =
      (inputWordLength 0 z + inputWordLength 1 z) + q.val :=
    (thirdOccurrenceEmbedding_val (inputWords z h) q).trans
      ((congrArg₂ Nat.add (inputWords_first_length z h)
        (congrArg (fun m => m + q.val) (inputWords_second_length z h))).trans
          (Nat.add_assoc _ _ _).symm)
  have hθ := hl.2.2.2.trans
    (congrArg₂ Nat.add (inputOccurrenceCount_eq_size z h).symm ho)
  apply RotationLocation.ext
  · exact (inputStreamLocation_isPhase true z h (thirdStreamIndex z h q)).trans
      ((congrArg (streamIsPhase true z) hi).trans (hm.1.trans hl.1.symm))
  · exact (inputStreamLocation_active true z h (thirdStreamIndex z h q)).trans
      ((congrArg (streamActive true z) hi).trans
        (hm.2.2.1.trans ((inputWords_third_get_val z h q).trans hl.2.1.symm)))
  · exact (inputStreamLocation_radial true z h (thirdStreamIndex z h q)).trans
      ((congrArg (streamRadial true z) hi).trans (hm.2.2.2.1.trans (hl.2.2.1.trans ho).symm))
  · exact (inputStreamLocation_angular true z h (thirdStreamIndex z h q)).trans
      ((congrArg (streamAngular true z) hi).trans (hm.2.2.2.2.trans hθ.symm))

/-- The phase block follows the adjointed tail in the left-accumulated stream. -/
theorem phaseStreamIndex_val (third : Bool) (z : List Bool) (i : Fin (inputDimension z)) :
    (phaseStreamIndex third z i).val = inputWordLength (tailWord third) z + i.val := rfl

/-- The final stream block reverses the natural first-word occurrence order. -/
theorem firstStreamIndex_val (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).first.length) :
    (firstStreamIndex third z h q).val = inputWordLength (tailWord third) z +
      inputDimension z + (inputWordLength 0 z - 1 - q.val) := by
  have hc := @Fin.val_cast (inputWords z h).first.length (inputWordLength 0 z)
    (inputWords_first_length z h) q
  simp only [firstStreamIndex, Fin.val_natAdd, Fin.val_rev]
  rw [hc]
  omega

/-- A computed phase factor selects its independent terminal phase coordinate. -/
theorem inputStreamLocation_phase (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (i : Fin (inputDimension z)) :
    inputStreamLocation third z h (phaseStreamIndex third z i) =
      .phase i (if third then thirdPhaseEmbedding (inputWords z h) i
        else secondPhaseEmbedding (inputWords z h) i) := by
  have hi := phaseStreamIndex_val third z i
  have hm := streamMetadata_phase third z i.isLt
  have hsize := (inputOccurrenceCount_eq_size z h).symm
  have hsource : (if third then thirdPhaseEmbedding (inputWords z h) i
      else secondPhaseEmbedding (inputWords z h) i).val =
        2 * inputOccurrenceCount z + (if third then inputDimension z else 0) + i.val := by
    cases third
    · change (secondPhaseEmbedding (inputWords z h) i).val =
        2 * inputOccurrenceCount z + 0 + i.val
      exact (secondPhaseEmbedding_val (inputWords z h) i).trans
        ((congrArg (fun m => m + (m + i.val)) hsize).trans (by omega))
    · change (thirdPhaseEmbedding (inputWords z h) i).val =
        2 * inputOccurrenceCount z + inputDimension z + i.val
      exact (thirdPhaseEmbedding_val (inputWords z h) i).trans
        ((congrArg (fun m => m + (m + (inputDimension z + i.val))) hsize).trans (by omega))
  apply RotationLocation.ext
  · exact (inputStreamLocation_isPhase third z h (phaseStreamIndex third z i)).trans
      ((congrArg (streamIsPhase third z) hi).trans hm.1)
  · exact (inputStreamLocation_active third z h (phaseStreamIndex third z i)).trans
      ((congrArg (streamActive third z) hi).trans hm.2.2.1)
  · exact (inputStreamLocation_radial third z h (phaseStreamIndex third z i)).trans
      ((congrArg (streamRadial third z) hi).trans hm.2.2.2.1)
  · exact (inputStreamLocation_angular third z h (phaseStreamIndex third z i)).trans
      ((congrArg (streamAngular third z) hi).trans (hm.2.2.2.2.trans hsource.symm))

private theorem firstWordInput_metadata (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).first.length) :
    let location := wordLocation (inputWords z h).first
      (rotationCoordinateEmbedding (inputWords z h)
        (firstOccurrenceEmbedding (inputWords z h))) q
    location.isPhase = false ∧ location.active = inputWordLabel 0 q.val z ∧
      location.radial = q.val ∧ location.angular = inputOccurrenceCount z + q.val := by
  have hl := wordRotationLocation_metadata (inputWords z h) (inputWords z h).first
    (firstOccurrenceEmbedding (inputWords z h)) q
  have ho := firstOccurrenceEmbedding_val (inputWords z h) q
  exact ⟨hl.1, hl.2.1.trans (inputWords_first_get_val z h q).symm, hl.2.2.1.trans ho,
    hl.2.2.2.trans (congrArg₂ Nat.add (inputOccurrenceCount_eq_size z h).symm ho)⟩

/-- A computed reversed first-word factor selects its first-word source coordinates. -/
theorem inputStreamLocation_first (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).first.length) :
    inputStreamLocation third z h (firstStreamIndex third z h q) =
      wordLocation (inputWords z h).first
        (rotationCoordinateEmbedding (inputWords z h)
          (firstOccurrenceEmbedding (inputWords z h))) q := by
  have hq : q.val < inputWordLength 0 z := by
    rw [← inputWords_first_length z h]
    exact q.isLt
  have hi := firstStreamIndex_val third z h q
  have hm := streamMetadata_first third z hq
  have hl := firstWordInput_metadata z h q
  generalize hlocation : wordLocation (inputWords z h).first
    (rotationCoordinateEmbedding (inputWords z h)
      (firstOccurrenceEmbedding (inputWords z h))) q = location at hl ⊢
  apply RotationLocation.ext
  · exact (inputStreamLocation_isPhase third z h (firstStreamIndex third z h q)).trans
      ((congrArg (streamIsPhase third z) hi).trans (hm.1.trans hl.1.symm))
  · exact (inputStreamLocation_active third z h (firstStreamIndex third z h q)).trans
      ((congrArg (streamActive third z) hi).trans (hm.2.2.1.trans hl.2.1.symm))
  · exact (inputStreamLocation_radial third z h (firstStreamIndex third z h q)).trans
      ((congrArg (streamRadial third z) hi).trans (hm.2.2.2.1.trans hl.2.2.1.symm))
  · exact (inputStreamLocation_angular third z h (firstStreamIndex third z h q)).trans
      ((congrArg (streamAngular third z) hi).trans (hm.2.2.2.2.trans hl.2.2.2.symm))

/-- Every second-word stream factor is adjointed. -/
theorem streamIsAdjoint_second (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).second.length) :
    streamIsAdjoint false z (secondStreamIndex z h q).val = true := by
  have hq : q.val < inputWordLength 1 z := by
    rw [← inputWords_second_length z h]
    exact q.isLt
  exact (congrArg (streamIsAdjoint false z) (secondStreamIndex_val z h q)).trans
    (streamMetadata_tail false z hq).2.1

/-- Every third-word stream factor is adjointed. -/
theorem streamIsAdjoint_third (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).third.length) :
    streamIsAdjoint true z (thirdStreamIndex z h q).val = true := by
  have hq : q.val < inputWordLength 2 z := by
    rw [← inputWords_third_length z h]
    exact q.isLt
  exact (congrArg (streamIsAdjoint true z) (thirdStreamIndex_val z h q)).trans
    (streamMetadata_tail true z hq).2.1

/-- Independent phase stream factors are not adjointed. -/
theorem streamIsAdjoint_phase (third : Bool) (z : List Bool) (i : Fin (inputDimension z)) :
    streamIsAdjoint third z (phaseStreamIndex third z i).val = false :=
  (congrArg (streamIsAdjoint third z) (phaseStreamIndex_val third z i)).trans
    (streamMetadata_phase third z i.isLt).2.1

/-- The reversed first-word stream factors are not adjointed. -/
theorem streamIsAdjoint_first (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (q : Fin (inputWords z h).first.length) :
    streamIsAdjoint third z (firstStreamIndex third z h q).val = false := by
  have hq : q.val < inputWordLength 0 z := by
    rw [← inputWords_first_length z h]
    exact q.isLt
  exact (congrArg (streamIsAdjoint third z) (firstStreamIndex_val third z h q)).trans
    (streamMetadata_first third z hq).2.1

end Sandwich
