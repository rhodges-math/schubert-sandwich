import SchubertSandwich.Paper.ConditionalTableProgram
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleRecordOrbit
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PackedOracleWorkerProof

/-! # The two endpoint requests preserve and reuse one local subroutine stack -/

namespace Sandwich

open Complexity RelativizedClasses CircuitIteration PackedOracleTransforms

private theorem tableWorkerFrame_rank (b : Polynomial ℕ) (p : OracleRecordProgram)
    (ctx word : List Bool) (remaining : ℕ) :
    (tableProgram b p).controller.index
      (phasedRecordFrame true false remaining (packedOracleWorkerPayload ctx word)) = remaining :=
        by
  simp only [RecordWordProgram.controller, tableProgram_index, tableMachineRecordIndex_spec,
    Nat.fromBitsLE_bits]

private theorem tableWorkerFrame_action (b : Polynomial ℕ) (p : OracleRecordProgram)
    (ctx word : List Bool) (remaining : ℕ) :
    let frame := phasedRecordFrame true false remaining (packedOracleWorkerPayload ctx word)
    (tableProgram b p).action frame =
      packedOracleWorkerAction p tableWorkerUsable tableWorkerEarlier tableWorkerFinish frame := by
  intro frame
  have tag : frame[0]?.getD false = true := rfl
  simp only [tableProgram, tag, ite_true]

private theorem tableWorkerFrame_seed (input header : List Bool) (remaining scale : ℕ)
    (second first : Bool) :
    tableWorkerFrame input header remaining scale second first =
      phasedRecordFrame true false remaining
        (packedOracleWorkerPayload (tableWorkerContext input header remaining scale second first)
          (pair [] (tableEndpointRequest header scale second))) := rfl

private theorem tableProgram_resume (b : Polynomial ℕ) (p : OracleRecordProgram) :
    (tableProgram b p).resume = packedOracleWorkerResume p := rfl

attribute [local irreducible] tableProgram tableWorkerFrame tableWorkerContext
  packedOracleWorkerAction packedOracleWorkerResume tableWorkerFinish tableWorkerUsable
  tableWorkerEarlier tableEndpointRequest in
/-- The endpoint simulator resumes after each verified earlier-record answer. -/
theorem tableWorker_replay (b : Polynomial ℕ) (p : OracleRecordProgram)
    (A : Set ℕ) (input header : List Bool) (remaining scale endpointSpace budget : ℕ)
    (second first bit answer : Bool)
    (run : p.PackedDecidesWithin A (tableEndpointRequest header scale second) bit endpointSpace) :
    let program := tableProgram b p
    let context := tableWorkerContext input header remaining scale second first
    let frame := fun word => phasedRecordFrame true false remaining (packedOracleWorkerPayload
      context word)
    let eval := RecordEvaluatesWithin (controller := program.controller) id budget
    (∀ word : List Bool, word.length ≤ endpointSpace → (frame word).length ≤ budget) →
    (∀ address : List Bool, let request := pair context address
      if tableWorkerUsable request then
        program.controller.index (tableWorkerEarlier request) < remaining ∧
          eval (tableWorkerEarlier request) (packedReply A address)
      else packedReply A address = false) →
    eval (frame (finalWord bit)) answer →
    eval (tableWorkerFrame input header remaining scale second first) answer := by
  intro program context frame eval fit reply rest
  obtain ⟨word, last, seed, trace, size, active, finished⟩ := run
  have complete : eval (frame (word last)) answer := by rw [finished]; exact rest
  rw [tableWorkerFrame_seed, ← seed]
  exact packedOracleWorker_evaluates p A program tableWorkerUsable tableWorkerEarlier
    tableWorkerFinish context word last remaining budget answer
    (fun j _ => tableWorkerFrame_rank b p context (word j) remaining)
    (fun j hj => fit (word j) (size j hj))
    (fun j _ => tableWorkerFrame_action b p context (word j) remaining)
    (fun _ _ _ => congrFun (tableProgram_resume b p) _)
    (fun j hj => by obtain ⟨tail, h⟩ := active j hj; rw [h]; rfl)
    trace (fun j _ => reply (p.packedRequest (word j))) complete

attribute [local irreducible] tableProgram tableWorkerFrame tableWorkerContext
  packedOracleWorkerAction packedOracleWorkerResume tableWorkerFinish tableWorkerUsable
  tableWorkerEarlier tableEndpointRequest in
/-- Read both endpoint digits under the same prefix and return their xor. -/
theorem tableWorker_twoReads (b : Polynomial ℕ) (p : OracleRecordProgram)
    (A : Set ℕ) (input header : List Bool) (remaining scale endpointSpace budget : ℕ)
    (first second : Bool)
    (run₀ : p.PackedDecidesWithin A (tableEndpointRequest header scale false) first endpointSpace)
    (run₁ : p.PackedDecidesWithin A (tableEndpointRequest header scale true) second endpointSpace) :
    let program := tableProgram b p
    let eval := RecordEvaluatesWithin (controller := program.controller) id budget
    (∀ mode previous, let context := tableWorkerContext input header remaining scale mode previous
      ∀ word : List Bool, word.length ≤ max 2 endpointSpace →
        (phasedRecordFrame true false remaining (packedOracleWorkerPayload context word)).length ≤
          budget) →
    (∀ mode previous, let context := tableWorkerContext input header remaining scale mode previous
      ∀ address, let request := pair context address
      if tableWorkerUsable request then
        program.controller.index (tableWorkerEarlier request) < remaining ∧
          eval (tableWorkerEarlier request) (packedReply A address)
      else packedReply A address = false) →
    eval (tableWorkerFrame input header remaining scale false false) (first ^^ second) := by
  intro program eval fit reply
  let context (mode previous : Bool) := tableWorkerContext input header remaining scale mode
    previous
  let finished (mode previous bit : Bool) := phasedRecordFrame true false remaining
    (packedOracleWorkerPayload (context mode previous) (finalWord bit))
  have action (mode previous bit : Bool) :
      program.controller.localAction (finished mode previous bit) =
        if mode then .answer (previous ^^ bit)
        else .next (tableWorkerFrame input header remaining scale true bit) := by
    change RecordAction.decode (program.action (finished mode previous bit)) = _
    rw [tableWorkerFrame_action, packedOracleWorkerAction_final]
    rw [tableWorkerFinish_spec input header remaining scale mode previous bit]
    cases mode <;> simp only [Bool.false_eq_true, ite_false, ite_true, RecordAction.decode_code]
  have finalFit (mode previous bit : Bool) : (finished mode previous bit).length ≤ budget :=
    fit mode previous _ (le_max_left _ _)
  have finalAction := action true first second
  simp only [ite_true] at finalAction
  have returns : eval (finished true first second) (first ^^ second) :=
    .answer (finalFit true first second) finalAction
  have runSecond : eval (tableWorkerFrame input header remaining scale true first) (first ^^
    second) :=
    tableWorker_replay b p A input header remaining scale endpointSpace budget true first second
      (first ^^ second) run₁ (fun w h => fit true first w (h.trans (le_max_right _ _)))
      (reply true first) returns
  have resumeFirst : eval (finished false false first) (first ^^ second) := by
    have next := action false false first
    simp only [Bool.false_eq_true, ite_false] at next
    refine .next (finalFit false false first) next ?_ runSecond
    rw [tableWorkerFrame_seed]
    exact (tableWorkerFrame_rank b p (context true first)
      (pair [] (tableEndpointRequest header scale true)) remaining).trans
        (tableWorkerFrame_rank b p (context false false) (finalWord first) remaining).symm
  exact tableWorker_replay b p A input header remaining scale endpointSpace budget false false first
    (first ^^ second) run₀ (fun w h => fit false false w (h.trans (le_max_right _ _)))
    (reply false false) resumeFirst

end Sandwich
