import SchubertSandwich.Paper.SignedCoefficientTraceCertificate

/-! # Constructing a checked certificate from the unique signed path -/

noncomputable section

namespace Sandwich

open Encodings

/-- Valid checkpoint arrays serialize to an accepted string with the same branch choices. -/
theorem encodeProductCheckpoints_spec (negative : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (choices : InputPathChoices z h)
    (trace : InputPathCheckpoints z h)
    (ht : ProductCheckpointsValid (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) choices trace negative) :
    let bits := encodeProductCheckpoints choices trace
    bits.length = dividedWitnessLength z ∧
      ∃ hs : DividedSignedChecked negative z bits,
        decodedProductChoices negative z bits h hs = choices := by
  let n := inputDimension z
  let L (word : Fin 3) := (dividedInputWord word z h).length
  let A := encodeDividedPhase choices.1 trace.1
  let B := encodeDividedPhase choices.2.1 trace.2.1
  let C := encodeDividedPhase choices.2.2 trace.2.2
  let bits := encodeProductCheckpoints choices trace
  have hLA : A.length = dividedPayloadBits 0 z := by
    unfold dividedPayloadBits
    rw [dividedWordLength_eq 0 z h]
    exact encodeDividedPhase_length choices.1 trace.1
  have hLB : B.length = dividedPayloadBits 1 z := by
    unfold dividedPayloadBits
    rw [dividedWordLength_eq 1 z h]
    exact encodeDividedPhase_length choices.2.1 trace.2.1
  have hLC : C.length = dividedPayloadBits 2 z := by
    unfold dividedPayloadBits
    rw [dividedWordLength_eq 2 z h]
    exact encodeDividedPhase_length choices.2.2 trace.2.2
  have hLen : bits.length = dividedWitnessLength z := by
    change (A ++ B ++ C).length = _
    simp only [List.length_append, hLA, hLB, hLC, dividedWitnessLength]
  obtain ⟨ha, hb, hc⟩ := dividedPayload_append z A B C hLA hLB hLC
  change dividedPayload 0 z bits = A at ha
  change dividedPayload 1 z bits = B at hb
  change dividedPayload 2 z bits = C at hc
  have bounds := productCheckpoints_bounds _ _ _ choices trace negative ht
  have hA (j : Fin (L 0 + 1)) (i : Fin n) : (trace.1 j).2 i < dividedFieldLimit n := by
    have he := bounds.1 j i
    unfold dividedFieldLimit
    omega
  have hB (j : Fin (L 1 + 1)) (i : Fin n) : (trace.2.1 j).2 i < dividedFieldLimit n := by
    have he := bounds.2.1 j i
    unfold dividedFieldLimit
    omega
  have hC (j : Fin (L 2 + 1)) (i : Fin n) : (trace.2.2 j).2 i < dividedFieldLimit n := by
    have he := bounds.2.2 j i
    unfold dividedFieldLimit
    omega
  have hphase (word : Fin 3) : DividedPhaseChecked word z (dividedPayload word z bits) := by
    fin_cases word
    · change DividedPhaseChecked 0 z (dividedPayload 0 z bits)
      rw [ha]
      exact encodedDividedPhase_valid 0 z h choices.1 _ trace.1 ht.1 hA
    · change DividedPhaseChecked 1 z (dividedPayload 1 z bits)
      rw [hb]
      exact encodedDividedPhase_valid 1 z h choices.2.1 _ trace.2.1 ht.2.1 hB
    · change DividedPhaseChecked 2 z (dividedPayload 2 z bits)
      rw [hc]
      exact encodedDividedPhase_valid 2 z h choices.2.2 _ trace.2.2 ht.2.2.1 hC
  have hStateA (j : Fin (L 0 + 1)) : dividedPayloadState 0 z bits j.val = trace.1 j := by
    rw [dividedPayloadState, ha]
    exact dividedPhaseState_encode choices.1 trace.1 hA j
  have hStateB (j : Fin (L 1 + 1)) : dividedPayloadState 1 z bits j.val = trace.2.1 j := by
    rw [dividedPayloadState, hb]
    exact dividedPhaseState_encode choices.2.1 trace.2.1 hB j
  have hStateC (j : Fin (L 2 + 1)) : dividedPayloadState 2 z bits j.val = trace.2.2 j := by
    rw [dividedPayloadState, hc]
    exact dividedPhaseState_encode choices.2.2 trace.2.2 hC j
  have hjoin : DividedTraceJunctions negative z bits := by
    apply (dividedTraceJunctions_iff negative z bits hphase).mpr
    rw [dividedWordLength_eq 0 z h, dividedWordLength_eq 1 z h, dividedWordLength_eq 2 z h]
    refine ⟨(hStateA 0).trans ht.1.1, (hStateB 0).trans ht.2.1.1, ?_,
      (hStateC (Fin.last (L 2))).trans ht.2.2.2⟩
    exact ((hStateC 0).trans ht.2.2.1.1).trans (congrArg₂ dividedProductState
      (hStateA (Fin.last (L 0))).symm (hStateB (Fin.last (L 1))).symm)
  let hs : DividedSignedChecked negative z bits := ⟨hphase 0, hphase 1, hphase 2, hjoin⟩
  refine ⟨hLen, hs, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · funext i
    apply Fin.ext
    change dividedPhaseCell n (dividedPayload 0 z bits) i.val 0 = _
    rw [ha]
    exact dividedPhaseChoice_encode choices.1 trace.1 hA i
  · funext i
    apply Fin.ext
    change dividedPhaseCell n (dividedPayload 1 z bits) i.val 0 = _
    rw [hb]
    exact dividedPhaseChoice_encode choices.2.1 trace.2.1 hB i
  · funext i
    apply Fin.ext
    change dividedPhaseCell n (dividedPayload 2 z bits) i.val 0 = _
    rw [hc]
    exact dividedPhaseChoice_encode choices.2.2 trace.2.2 hC i

end Sandwich
