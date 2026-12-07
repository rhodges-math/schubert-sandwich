import SchubertSandwich.Paper.ConditionalEndpointStack
import SchubertSandwich.Paper.ConditionalEndpointEliminationCall

/-! # Evaluate one Renegar output bit by its virtual coefficient input -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

variable {ι : Type*} {f d L q r : ℕ} {source : List Bool}
  {p : TargetRationalProgram ι} {free : ι ≃ Fin f} {literals : RationalProgramLiterals p}
  {lo : ι → ℤ} {out : Fin d → Fin p.size} {Dout : Fin d → ι → Fin p.size}
  {m : Fin d → Fin (targetRadiusExponent d L + 1)}

local notation "A[" s "," t "]" => endpointPrefixOracle s t

attribute [local irreducible] endpointLiteralWorker endpointMachineShape
  endpointEliminationFormula endpointCoefficientWidth endpointMachineSpacing endpointQEPhase

private theorem endpointEliminationResolver (elimination : TM q) (roots : TM r) (b : Polynomial ℕ)
    (boot rootLiteral main resumeMain : List Bool → List Bool) (context input : List Bool)
    (oracle : Set ℕ) (zero : 0 ∉ oracle) (frameWidth : ℕ)
    (correct : ∀ i : Fin input.length,
      endpointReadReply oracle (endpointLiteralWorker b (pair context i.val.bits)) = input.get i)
    (leaves : ∀ i : Fin input.length, (endpointOracleLeaf
      ((endpointLiteralWorker b (pair context i.val.bits)).drop 1)).length ≤ frameWidth) :
    IndexedPacketResolverWithin ((endpointStack b elimination roots boot rootLiteral main
      resumeMain).withOracle oracle) (endpointEliminationCall b) context
      (recordPhaseRank 4 0 1) frameWidth input.get := by
  classical
  intro i
  let request := pair context i.val.bits
  let word := endpointLiteralWorker b request
  have value : endpointReadReply oracle word = input.get i := correct i
  by_cases asks : word[0]?.getD false = true
  · right
    let child := endpointOracleLeaf (word.drop 1)
    refine ⟨child, ite_eq_left asks, ?_, ?_⟩
    · change Nat.fromBitsLE (phasedRecordIndex (phasedRecordFrame false false 0 (word.drop 1))) <
        recordPhaseRank 4 0 1
      rw [phasedRecordIndex_spec]
      decide
    · rw [← value, endpointReadReply, ite_eq_left asks]
      exact endpointStack_leaf_word b elimination roots boot rootLiteral main resumeMain
        oracle zero (word.drop 1) frameWidth (leaves i)
  · left
    change endpointEliminationCall b request = [false, input.get i]
    rw [← value]
    change (if word[0]?.getD false then true :: endpointOracleLeaf (word.drop 1)
      else [false, word[1]?.getD false]) = _
    rw [endpointReadReply, ite_eq_right asks, ite_eq_right asks]

private theorem endpointIndexedPhase_run (elimination : TM q) (roots : TM r) (b : Polynomial ℕ)
    (boot rootLiteral main resumeMain : List Bool → List Bool) (A : Set ℕ)
    (zero : 0 ∉ A) (context input shape : List Bool) (position allowance frameWidth : ℕ)
    (value : Bool)
    (decided : DecidesBitWithin elimination (indexedReadRequest shape position input) value
      allowance)
    (correct : ∀ i : Fin input.length,
      endpointReadReply A (endpointLiteralWorker b (pair context i.val.bits)) = input.get i)
    (leaves : ∀ i : Fin input.length, (endpointOracleLeaf
      ((endpointLiteralWorker b (pair context i.val.bits)).drop 1)).length ≤ frameWidth)
    (charge : 6 * ((indexedWorkerHeader shape position).length + input.length.size + allowance) +
      2 * context.length + 24 +
      windowStateWidth q (Fintype.card elimination.Q) (allowance + 3) ≤ frameWidth) :
    let program := (endpointStack b elimination roots boot rootLiteral main resumeMain).withOracle A
    RecordEvaluatesWithin (controller := program.controller) id frameWidth
      (startIndexedPhase elimination true false 0 shape position input.length allowance context)
      value := by
  intro program
  have read := endpointEliminationResolver elimination roots b boot rootLiteral main resumeMain
    context input A zero frameWidth correct leaves
  let header := indexedWorkerHeader shape position
  have actual : DecidesBitWithin elimination (header ++ List.ofFn input.get) value allowance := by
    rw [List.ofFn_get]
    simpa only [indexedReadRequest_eq_header] using decided
  have action (payload : List Bool) : program.action (phasedRecordFrame true false 0 payload) =
      virtualPhaseAction elimination (endpointEliminationCall b) (phasedRecordFrame true false 0
        payload) :=
    endpointStack_action b elimination roots boot rootLiteral main resumeMain A
      true false rfl 0 payload
  have resume (payload : List Bool) (bit : Bool) :
      let x := pair (phasedRecordFrame true false 0 payload) [bit]
      program.resume x = virtualPhaseResume elimination x :=
    phasedResumeDispatch_spec (fun _ => []) (virtualPhaseResume elimination)
      (virtualPhaseResume roots) resumeMain true false 0 payload bit
  exact RecordEvaluatesWithin.of_virtualPhase program elimination true false 0 header context
    input.get (endpointEliminationCall b) value actual action resume rfl read
    (by simpa only [Nat.size_zero, Nat.mul_zero, Nat.zero_add] using charge)

/-- Only midpoint reads suspend the Renegar routine and consult the prefix membership. -/
theorem endpointQEPhase_evaluates (elimination : TM q) (roots : TM r) (b : Polynomial ℕ)
    (allow : List Bool → ℕ) (boot rootLiteral main resumeMain : List Bool → List Bool)
    (data : TargetSlabReadback source p free literals lo out Dout m) (start : ℕ) (pivot : Fin d)
    (full : Bool) (wholeChart : (!(chartPacketFace (targetMachineChartSource source))[0]?.getD
      false) =
      full) (positive : 0 < endpointMachineSpacing b source) (table : Fin L → Bool)
    (position frameWidth : ℕ) (value : Bool) :
    let context := pair source (pair start.bits pivot.val.bits)
    let spacing := endpointMachineSpacing b source
    let F := endpointEliminationFormula p free literals.literal lo out Dout pivot full spacing
      start table m
    let width := endpointCoefficientWidth spacing d L 4
    let input := F.inputWord 2 width
    let header := indexedWorkerHeader (F.shape 2 width).wire position
    let program := (endpointStack b elimination roots boot rootLiteral main resumeMain).withOracle
      A[start, table]
    DecidesBitWithin elimination (indexedReadRequest (F.shape 2 width).wire position input) value
      (allow source) →
    (∀ i < input.length,
      (endpointOracleLeaf ((endpointLiteralWorker b (pair context i.bits)).drop 1)).length ≤
        frameWidth) →
    6 * (header.length + input.length.size + allow source) + 2 * context.length + 24 +
      windowStateWidth q (Fintype.card elimination.Q) (allow source + 3) ≤ frameWidth →
    RecordEvaluatesWithin (controller := program.controller) id frameWidth
      (endpointQEPhase elimination b allow (pair context position.bits)) value := by
  classical
  intro context spacing F width input header program decided leaves charge
  have shape : endpointMachineShape b source = F.shape 2 width :=
    endpointMachineShape_spec data b start pivot full table
  have zero : 0 ∉ A[start, table] := by rintro ⟨_, h, _, _⟩; omega
  have correct (i : Fin input.length) :
      endpointReadReply A[start, table] (endpointLiteralWorker b (pair context i.val.bits)) =
        input.get i := by
    have here := endpointLiteralWorker_readback data b start pivot full wholeChart positive table
      i.val
    change _ = input[i.val]?.getD false at here
    rwa [List.getElem?_eq_getElem i.isLt, Option.getD_some] at here
  have h := endpointIndexedPhase_run elimination roots b boot rootLiteral main resumeMain
    A[start, table] zero context input (F.shape 2 width).wire position (allow source) frameWidth
    value decided correct (fun i => leaves i.val i.isLt) charge
  unfold endpointQEPhase
  simp only [pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits,
    show pairFst context = source from pairFst_pair _ _, shape,
    ← F.inputWord_length_literalLength 2 width]
  exact h

end Sandwich
