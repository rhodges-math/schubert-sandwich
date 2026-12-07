import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PackedOracleWorker
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedRecordEvaluation

/-! # Replaying an oracle orbit with verified recursive membership calls -/

namespace RelativizedClasses

open Complexity CircuitIteration PackedOracleTransforms

private theorem workerAction_step (op : OracleRecordProgram) (usable : List Bool → Bool)
    (earlier finish : List Bool → List Bool) (context word : List Bool) (rank : ℕ)
    (active : word[0]?.getD false = false) :
    let frame := phasedRecordFrame true false rank (packedOracleWorkerPayload context word)
    let request := pair context (op.packedRequest word)
    packedOracleWorkerAction op usable earlier finish frame =
      if usable request then (RecordAction.request (earlier request) frame).code id
      else
        (RecordAction.next (phasedRecordFrame true false rank (packedOracleWorkerPayload context
          (recordWordRound (op.afterReply false) word)))).code id := by
  simp only [packedOracleWorkerAction, phasedRecordPayload_spec, packedOracleWorkerPayload,
    pairFst_pair, pairSnd_pair, active, Bool.false_eq_true, ite_false]
  by_cases h : usable (pair context (op.packedRequest word)) = true <;>
    simp [h, packedOracleWorkerAdvance, phasedRecordPayload_spec, packedOracleWorkerPayload,
      replacePhasePayload_spec, RecordAction.code]

/-- The finished endpoint subroutine passes its single result bit to the table continuation. -/
theorem packedOracleWorkerAction_final (op : OracleRecordProgram) (usable : List Bool → Bool)
    (earlier finish : List Bool → List Bool) (context : List Bool) (rank : ℕ) (bit : Bool) :
    packedOracleWorkerAction op usable earlier finish (phasedRecordFrame true false rank
      (packedOracleWorkerPayload context (finalWord bit))) = finish (pair context [bit]) := by
  simp only [packedOracleWorkerAction, phasedRecordPayload_spec, packedOracleWorkerPayload,
    pairFst_pair, pairSnd_pair, finalWord, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ite_true]

/-- A finite packed run can be replayed inside a larger record, replacing each nonempty
membership address with an evaluated earlier record. -/
theorem packedOracleWorker_evaluates (op : OracleRecordProgram) (A : Set ℕ)
    (outer : RecordWordProgram) (usable : List Bool → Bool) (earlier finish : List Bool → List Bool)
    (context : List Bool)
    (words : ℕ → List Bool) (last rank width : ℕ) (answer : Bool) :
    let frame := fun j => phasedRecordFrame true false rank
      (packedOracleWorkerPayload context (words j))
    let eval := RecordEvaluatesWithin (controller := outer.controller) id width
    (∀ j ≤ last, outer.controller.index (frame j) = rank) →
    (∀ j ≤ last, (frame j).length ≤ width) →
    (∀ j ≤ last, outer.action (frame j) = packedOracleWorkerAction op usable earlier finish (frame
      j)) →
    (∀ j < last, ∀ reply, outer.resume (pair (frame j) [reply]) =
      packedOracleWorkerResume op (pair (frame j) [reply])) →
    (∀ j < last, (words j)[0]?.getD false = false) →
    (∀ j < last, words (j + 1) = recordWordRound (op.withOracle A) (words j)) →
    (∀ j < last, let address := op.packedRequest (words j)
      let request := pair context address
      if usable request then outer.controller.index (earlier request) < rank ∧
        eval (earlier request) (packedReply A address)
      else packedReply A address = false) →
    eval (frame last) answer →
    eval (frame 0) answer := by
  intro frame eval index charge actions resumes active steps query finishAt
  have back : ∀ fuel j, j + fuel = last → eval (frame j) answer := by
    intro fuel
    induction fuel with
    | zero =>
      intro j hj
      have e : j = last := by omega
      exact e ▸ finishAt
    | succ fuel ih =>
      intro j hj
      have lt : j < last := by omega
      have hnext := ih (j + 1) (by omega)
      have idx := index j lt.le
      have idxNext := index (j + 1) (by omega)
      let address := op.packedRequest (words j)
      let request := pair context address
      have act : outer.action (frame j) =
          if usable request then (RecordAction.request (earlier request) (frame j)).code id
          else
            (RecordAction.next (phasedRecordFrame true false rank (packedOracleWorkerPayload
              context (recordWordRound (op.afterReply false) (words j))))).code id :=
        (actions j lt.le).trans (workerAction_step op usable earlier finish context (words j) rank
          (active j lt))
      have reads := query j lt
      change (if usable request then outer.controller.index (earlier request) < rank ∧
        eval (earlier request) (packedReply A address) else packedReply A address = false) at reads
      by_cases live : usable request = true
      · rw [ite_eq_left live] at reads
        obtain ⟨decreases, child⟩ := reads
        have localAction : outer.controller.localAction (frame j) =
            .request (earlier request) (frame j) := by
          change RecordAction.decode (outer.action (frame j)) = _
          rw [act, ite_eq_left live, RecordAction.decode_code]
        have resumeEq : outer.controller.resume (frame j) (packedReply A address) = frame (j + 1)
          := by
          change outer.resume (pair (frame j) [packedReply A address]) = _
          rw [resumes j lt]
          change packedOracleWorkerResume op
              (pair (phasedRecordFrame true false rank (packedOracleWorkerPayload context (words
                j)))
                [packedReply A address]) = _
          rw [packedOracleWorkerResume_spec, op.packedAdvance_oracle]
          simp only [frame, steps j lt]
        refine .request (charge j lt.le) (charge j lt.le) localAction
          (idx.symm ▸ decreases) rfl ?_ child ?_
        · change outer.controller.index (outer.controller.resume (frame j) (packedReply A
            address)) =
            outer.controller.index (frame j)
          rw [resumeEq]
          exact idxNext.trans idx.symm
        · exact resumeEq.symm ▸ hnext
      · have nextWord : words (j + 1) = recordWordRound (op.afterReply false) (words j) := by
          rw [steps j lt, ← op.packedAdvance_oracle]
          change recordWordRound (op.afterReply (packedReply A address)) (words j) = _
          rw [ite_eq_right live] at reads
          rw [reads]
        refine .next (charge j lt.le) ?_ (idxNext.trans idx.symm) hnext
        change RecordAction.decode (outer.action (frame j)) = _
        rw [act, ite_eq_right live, RecordAction.decode_code]
        simp only [frame, nextWord]
  exact back last 0 (Nat.zero_add _)

end RelativizedClasses
