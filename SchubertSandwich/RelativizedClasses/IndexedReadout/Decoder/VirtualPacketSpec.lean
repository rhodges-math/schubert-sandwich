import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualPacket
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualWorkerTrace

/-! # A packed machine resumes the same transition after an indexed read -/

namespace RelativizedClasses

open Complexity CircuitIteration

variable {k : ℕ} {M : TM k}

/-- Form the compact word of a virtual machine with its immutable descriptor. -/
noncomputable def VirtualWorkerState.packet (worker : VirtualWorkerState M) (header metadata
    : List Bool)
    (length allowance : ℕ) : List Bool :=
  packVirtualWorker header length.bits (List.replicate allowance true) metadata
    (pair worker.configuration.inputHead.bits
      (windowStateBits M (worker.configuration.withInputTape worker.lastInput) (allowance + 3)))

/-- The transition updates the machine while retaining every descriptor field. -/
theorem virtualPacketAdvance_spec (worker next : VirtualWorkerState M) (header metadata : List Bool)
    (length allowance : ℕ) (symbol : Γ)
    (fit : FitsTableauWindow (worker.configuration.withSymbol symbol) (allowance + 3))
    (hstep : worker.step symbol = some next) :
    virtualPacketAdvance M (worker.packet header metadata length allowance) symbol.encode =
      next.packet header metadata length allowance := by
  cases he : worker.configuration.step M symbol with
  | none => simp [VirtualWorkerState.step, he] at hstep
  | some cfg =>
    simp only [VirtualWorkerState.step, he, Option.map_some, Option.some.injEq] at hstep
    subst next
    simp only [VirtualWorkerState.packet, virtualPacketAdvance, packVirtualWorker,
      virtualWorkerAllowanceField, pairFst_pair, pairSnd_pair, List.length_replicate]
    rw [virtualWorkerStep_spec M worker.configuration cfg worker.lastInput symbol (by omega) fit he]

/-- The current simulated tape position requests either a terminal answer, a direct symbol
or one address of a literal. -/
theorem virtualPacket_view (worker : VirtualWorkerState M) (header metadata : List Bool)
    (length allowance : ℕ) :
    let packet := worker.packet header metadata length allowance
    virtualWorkerView M (virtualWorkerHeaderField packet) (virtualWorkerLengthField packet)
        (pairSnd packet) =
      if worker.configuration.state = M.qhalt then
        [true, decide (worker.configuration.output.cells 1 = Γ.one)]
      else false :: (virtualSymbolRequest header length worker.configuration.inputHead).code := by
  simp only [VirtualWorkerState.packet, packVirtualWorker, virtualWorkerHeaderField,
    virtualWorkerLengthField, pairFst_pair, pairSnd_pair]
  exact virtualWorkerView_spec M worker.configuration worker.lastInput header length (allowance + 3)

/-- The termination tag returns the source verdict. -/
theorem virtualPacketAction_answer (worker : VirtualWorkerState M) (header metadata : List Bool)
    (length allowance : ℕ) (resolve : List Bool → List Bool) (bit : Bool)
    (halted : worker.configuration.state = M.qhalt)
    (value : worker.configuration.output.cells 1 = Γ.ofBool bit) :
    virtualPacketAction M resolve (worker.packet header metadata length allowance) =
      [false, false, bit] := by
  unfold virtualPacketAction
  rw [virtualPacket_view]
  cases bit <;> simp [halted, value, Γ.ofBool]

/-- A direct marker or header bit advances the machine without suspending any frame. -/
theorem virtualPacketAction_symbol (worker next : VirtualWorkerState M) (header metadata
    : List Bool)
    (length allowance : ℕ) (resolve : List Bool → List Bool) (symbol : Γ)
    (running : worker.configuration.state ≠ M.qhalt)
    (hrequest : virtualSymbolRequest header length worker.configuration.inputHead = .symbol symbol)
    (fit : FitsTableauWindow (worker.configuration.withSymbol symbol) (allowance + 3))
    (hstep : worker.step symbol = some next) :
    virtualPacketAction M resolve (worker.packet header metadata length allowance) =
      true :: false :: next.packet header metadata length allowance := by
  unfold virtualPacketAction
  rw [virtualPacket_view, ite_eq_right running, hrequest]
  simp only [VirtualSymbolRequest.code, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Bool.false_eq_true, ite_false, List.drop_succ_cons, List.drop_zero,
    virtualPacketAdvance_spec worker next header metadata length allowance symbol fit hstep]

/-- Calling an earlier record leaves the entire packet ready for the returned bit. -/
theorem virtualPacketAction_child (worker : VirtualWorkerState M) (header metadata : List Bool)
    (length allowance : ℕ) (resolve : List Bool → List Bool) (index : ℕ) (child : List Bool)
    (running : worker.configuration.state ≠ M.qhalt)
    (hrequest : virtualSymbolRequest header length worker.configuration.inputHead = .literal index)
    (hresolve : resolve (pair metadata index.bits) = true :: child) :
    virtualPacketAction M resolve (worker.packet header metadata length allowance) =
      false :: true :: pair child (worker.packet header metadata length allowance) := by
  unfold virtualPacketAction
  rw [virtualPacket_view, ite_eq_right running, hrequest]
  simp only [VirtualSymbolRequest.code, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Bool.false_eq_true, ite_false, ite_true, List.drop_succ_cons, List.drop_zero,
    VirtualWorkerState.packet, packVirtualWorker, virtualWorkerMetadataField,
    pairFst_pair, pairSnd_pair, hresolve]

/-- An immediate indexed literal advances the machine directly. -/
theorem virtualPacketAction_literal (worker next : VirtualWorkerState M) (header metadata
    : List Bool)
    (length allowance : ℕ) (resolve : List Bool → List Bool) (index : ℕ) (value : Bool)
    (running : worker.configuration.state ≠ M.qhalt)
    (hrequest : virtualSymbolRequest header length worker.configuration.inputHead = .literal index)
    (hresolve : resolve (pair metadata index.bits) = [false, value])
    (fit : FitsTableauWindow (worker.configuration.withSymbol (Γ.ofBool value)) (allowance + 3))
    (hstep : worker.step (Γ.ofBool value) = some next) :
    virtualPacketAction M resolve (worker.packet header metadata length allowance) =
      true :: false :: next.packet header metadata length allowance := by
  unfold virtualPacketAction
  rw [virtualPacket_view, ite_eq_right running, hrequest]
  have hsymbol : (Γ.ofBool value).encode = [false, value] := by cases value <;> rfl
  have hmeta : virtualWorkerMetadataField (worker.packet header metadata length allowance) =
      metadata := by
    simp [VirtualWorkerState.packet, packVirtualWorker, virtualWorkerMetadataField]
  simp only [VirtualSymbolRequest.code, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Bool.false_eq_true, ite_false, ite_true, List.drop_succ_cons, List.drop_zero,
    hmeta, hresolve]
  rw [← hsymbol, virtualPacketAdvance_spec worker next header metadata length allowance
    (Γ.ofBool value) fit hstep]

/-- Resuming a saved packet with a certified bit completes the requested transition. -/
theorem virtualPacketResume_spec (worker next : VirtualWorkerState M) (header metadata : List Bool)
    (length allowance : ℕ) (bit : Bool)
    (fit : FitsTableauWindow (worker.configuration.withSymbol (Γ.ofBool bit)) (allowance + 3))
    (hstep : worker.step (Γ.ofBool bit) = some next) :
    virtualPacketResume M (pair (worker.packet header metadata length allowance) [bit]) =
      next.packet header metadata length allowance := by
  have hsymbol : (Γ.ofBool bit).encode = [false, bit] := by cases bit <;> rfl
  simp only [virtualPacketResume, pairFst_pair, pairSnd_pair, List.getElem?_cons_zero,
    Option.getD_some]
  rw [← hsymbol, virtualPacketAdvance_spec worker next header metadata length allowance
    (Γ.ofBool bit) fit hstep]

end RelativizedClasses
