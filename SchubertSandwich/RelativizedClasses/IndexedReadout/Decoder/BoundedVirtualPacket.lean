import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedRecordEvaluation
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.IndexedRecordFrameBound

/-! # The polynomial frame charge follows the real symbol trace of each indexed call -/

namespace RelativizedClasses

open Complexity CircuitIteration Function

/-- Literal requests preserve a certified record space charge through the given child runs. -/
def IndexedPacketResolverWithin (program : RecordWordProgram) (resolve : List Bool → List Bool)
    (metadata : List Bool) (rank width : ℕ) {length : ℕ} (literal : Fin length → Bool) : Prop :=
  ∀ i : Fin length,
    resolve (pair metadata i.val.bits) = [false, literal i] ∨
    ∃ child, resolve (pair metadata i.val.bits) = true :: child ∧
      program.controller.index child < rank ∧
      RecordEvaluatesWithin (controller := program.controller) id width child (literal i)

private theorem boundedWorkerRunning {k : ℕ} {M : TM k}
    {before after : VirtualWorkerState M} {symbol : Γ} (step : before.step symbol = some after) :
    before.configuration.state ≠ M.qhalt := by
  intro h
  simp [VirtualWorkerState.step, VirtualInputCfg.step, h] at step

/-- The concrete virtual simulation charges only the binary input head and its bounded writable
tapes. -/
theorem RecordEvaluatesWithin.of_virtualPhase (program : RecordWordProgram)
    {k length space width : ℕ} (M : TM k) (low high : Bool) (record : ℕ)
    (header metadata : List Bool) (literal : Fin length → Bool)
    (resolve : List Bool → List Bool) (answer : Bool)
    (decided : DecidesBitWithin M (header ++ List.ofFn literal) answer space)
    (hact : ∀ packet, program.action (phasedRecordFrame low high record packet) =
      virtualPhaseAction M resolve (phasedRecordFrame low high record packet))
    (hresume : ∀ packet bit, program.resume (pair (phasedRecordFrame low high record packet)
      [bit]) =
      virtualPhaseResume M (pair (phasedRecordFrame low high record packet) [bit]))
    (hindex : program.index = phasedRecordIndex)
    (hreads : IndexedPacketResolverWithin program resolve metadata
      (recordPhaseRank 4 record (low.toNat + 2 * high.toNat)) width literal)
    (hwidth : 2 * record.size + 6 * (header.length + length.size + space) + 2 * metadata.length
      + 24 +
      windowStateWidth k (Fintype.card M.Q) (space + 3) ≤ width) :
    RecordEvaluatesWithin (controller := program.controller) id width
      (phasedRecordFrame low high record
        (startVirtualPacket M header length.bits (List.replicate space true) metadata)) answer := by
  let wrap := phasedRecordFrame low high record
  let packet (worker : VirtualWorkerState M) := worker.packet header metadata length space
  let cells := indexedLiteralCells header literal
  let rank := recordPhaseRank 4 record (low.toNat + 2 * high.toNat)
  have localAction (w : List Bool) : program.controller.localAction (wrap w) =
      (RecordAction.decode (virtualPacketAction M resolve w)).wrapWorker wrap := by
    simp only [wrap, RecordWordProgram.controller, hact, virtualPhaseAction_spec,
      wrapVirtualPacketAction, RecordAction.decode_code]
  have restore (w : List Bool) (bit : Bool) :
      program.controller.resume (wrap w) bit = wrap (virtualPacketResume M (pair w [bit])) := by
    simp only [wrap, RecordWordProgram.controller, hresume, virtualPhaseResume_spec]
  have sameRank (w : List Bool) : program.controller.index (wrap w) = rank := by
    simp only [wrap, rank, RecordWordProgram.controller, hindex, phasedRecordIndex_spec]
  have charge (worker : VirtualWorkerState M) (reach : VirtualWorkerState.reaches cells
      (VirtualWorkerState.init M) worker) : (wrap (packet worker)).length ≤ width :=
    (indexedRecordFrame_length_le low high record header metadata literal worker ⟨answer,
      decided⟩ reach).trans hwidth
  obtain ⟨virtual, trace, halted, value⟩ := VirtualInputCfg.reaches_indexed_of_decides M
    header literal answer decided
  obtain ⟨finish, hfinishCfg, hfinish⟩ := VirtualWorkerState.reaches_of_source trace
  have finishHalt : finish.configuration.state = M.qhalt := hfinishCfg.symm ▸ halted
  have finishVal : finish.configuration.output.cells 1 = Γ.ofBool answer := hfinishCfg.symm ▸ value
  have back (worker : VirtualWorkerState M) (runTo : VirtualWorkerState.reaches cells
      (VirtualWorkerState.init M) worker) (suffix : VirtualWorkerState.reaches cells worker
        finish) :
      RecordEvaluatesWithin (controller := program.controller) id width (wrap (packet worker))
        answer := by
    induction suffix using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine RecordEvaluatesWithin.answer (code := id) (frame := wrap (packet finish))
        (charge _ runTo) ?_
      rw [localAction, virtualPacketAction_answer _ _ _ _ _ _ _ finishHalt finishVal]
      rfl
    | @head old next step rest ih =>
      have oldRun := old.reaches_configuration runTo
      rw [show cells = indexedLiteralCells header literal from rfl, indexedLiteralCells_eq]
        at oldRun
      have hfit (symbol : Γ) : FitsTableauWindow (old.configuration.withSymbol symbol)
        (space + 3) :=
        VirtualInputCfg.withSymbol_fits M (header ++ List.ofFn literal) decided.1 _ oldRun symbol
      have running := boundedWorkerRunning step
      have hread := virtualSymbolRequest_spec header literal old.configuration.inputHead
      have nextRun := ih (runTo.tail step)
      cases hrequest : virtualSymbolRequest header length old.configuration.inputHead with
      | symbol sym =>
        rw [hrequest] at hread
        change old.step (indexedLiteralCells header literal old.configuration.inputHead)
          = some next at step
        rw [hread] at step
        refine RecordEvaluatesWithin.next (code := id) (frame := wrap (packet old)) (after :=
          wrap (packet next))
          (charge _ runTo) ?_ ((sameRank _).trans (sameRank _).symm) nextRun
        rw [localAction, virtualPacketAction_symbol old next header metadata length space
          resolve sym running
          hrequest (hfit sym) step]
        rfl
      | literal i =>
        rw [hrequest] at hread
        obtain ⟨bound, hbit⟩ := hread
        let j : Fin length := ⟨i, bound⟩
        change cells old.configuration.inputHead = Γ.ofBool (literal j) at hbit
        rw [hbit] at step
        rcases hreads j with direct | ⟨child, request, earlier, read⟩
        · refine RecordEvaluatesWithin.next (code := id) (frame := wrap (packet old)) (after :=
          wrap (packet next))
            (charge _ runTo) ?_ ((sameRank _).trans (sameRank _).symm) nextRun
          rw [localAction, virtualPacketAction_literal old next header metadata length space
            resolve i (literal j)
            running hrequest direct (hfit _) step]
          rfl
        · have hret : program.controller.resume (wrap (packet old)) (literal j) =
              wrap (packet next) := by
            rw [restore, virtualPacketResume_spec old next header metadata length space _
              (hfit _) step]
          refine RecordEvaluatesWithin.request (code := id) (frame := wrap (packet old))
            (saved := wrap (packet old)) (charge _ runTo) (charge _ runTo) ?_
            (by rw [sameRank]; exact earlier) rfl (by rw [hret, sameRank, sameRank]) read
              (hret.symm ▸ nextRun)
          rw [localAction, virtualPacketAction_child old header metadata length space
            resolve i child
            running hrequest request]
          simp [RecordAction.decode, RecordAction.wrapWorker, packet]
  rw [startVirtualPacket_spec]
  exact back _ Relation.ReflTransGen.refl hfinish

end RelativizedClasses
