import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.PackedReadoutController
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutCapacity

/-! # Canonical replies to active readout requests -/

namespace RelativizedClasses

open Complexity

/-- A detached reply comes from an addressed descriptor query, one literal, or an internal move. -/
def ReadoutAction.AnsweredWithin {k : ℕ} (descriptor : TM k)
    (word : List Bool) (budget : ℕ) (action : ReadoutAction) (answer : List Bool) : Prop :=
  match action with
  | .returned _ => False
  | .internal => answer = []
  | .descriptor request =>
    ∃ workspace, request.length + workspace + 2 ≤ budget ∧
      TranscribesWithin descriptor request answer workspace
  | .literal address =>
    ∃ inside : Nat.fromBitsLE address < word.length,
      address.length + 2 ≤ budget ∧ answer = [word[Nat.fromBitsLE address]]

/-- Zero padding and the purely local return instructions need no callback reply. -/
def ParallelBitCircuit.parkedReply (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) (state : ParallelReadState circuit.width) :
    List Bool :=
  match state with
  | .read 0 wire _ =>
    if actual : wire.val < circuit.literalCount then [literals ⟨wire.val, actual⟩] else []
  | _ => circuit.readoutAnswer literals state

/-- Using an empty reply for a padded zero wire preserves the indexed state transition. -/
theorem packedReadoutNext_parkedReply {circuit : ParallelBitCircuit}
    (environment : List Bool) (literals : Fin circuit.literalCount → Bool)
    {old next : ParallelReadState circuit.width}
    (active : ∀ v, old ≠ .ret v []) (step : circuit.readStep literals old = some next) :
    packedReadoutNext
      (pair (packedReadoutFrame environment old) (circuit.parkedReply literals old)) =
      packedReadoutFrame environment next := by
  cases old with
  | ret bit stack => exact packedReadoutNext_code environment literals active step
  | read layer wire stack =>
    cases layer with
    | succ lower => exact packedReadoutNext_code environment literals active step
    | zero =>
      by_cases actual : wire.val < circuit.literalCount
      · have equal : circuit.parkedReply literals (.read 0 wire stack) =
            circuit.readoutAnswer literals (.read 0 wire stack) := by
          simp [ParallelBitCircuit.parkedReply, ParallelBitCircuit.readoutAnswer,
            ParallelBitCircuit.layer, actual]
        rw [equal]
        exact packedReadoutNext_code environment literals active step
      · have h : circuit.parkedReply literals (.read 0 wire stack) = [] := by
          simp [ParallelBitCircuit.parkedReply, actual]
        have z : circuit.readoutAnswer literals (.read 0 wire stack) = [false] := by
          simp [ParallelBitCircuit.readoutAnswer, ParallelBitCircuit.layer, actual]
        rw [h, ← packedReadoutNext_code environment literals active step, z,
          packedReadoutFrame_active environment _ active]
        simp [packedReadoutNext, advanceReadoutFrame, indexedReadoutWordStep,
          ParallelReadState.code]

/-- For a live state the dispatcher emits only the reply that the state transition uses. -/
theorem readoutReply_is_valid {k : ℕ} (descriptor : TM k)
    (circuit : ParallelBitCircuit) (shape : List Bool) (index : Fin circuit.resultCount)
    (literals : Fin circuit.literalCount → Bool) (state : ParallelReadState circuit.width)
    (addresses : state.LayersFit circuit.depth) (nonterminal : ∀ v, state ≠ .ret v [])
    (constant budget : ℕ) (fits : (constant + 13) * circuit.addressSpace shape.length ≤ budget)
    (description : ∀ request : ParallelDescriptionQuery circuit,
      TranscribesWithin descriptor (pair shape request.code) request.answer
        (constant * circuit.addressSpace shape.length)) :
    (readoutAction (pair (readoutEnvironment circuit shape index.val) state.code)).AnsweredWithin
      descriptor (indexedReadRequest shape index.val (List.ofFn literals)) budget
      (circuit.parkedReply literals state) := by
  cases state with
  | ret bit stack =>
    cases stack with
    | nil => exact False.elim (nonterminal bit rfl)
    | cons frame tail => rw [readoutAction_pending]; rfl
  | read layer wire stack =>
    cases layer with
    | zero =>
      by_cases actual : wire.val < circuit.literalCount
      · rw [readoutAction_literal circuit shape index.val wire stack actual]
        let offset := 2 * (pair shape index.val.bits).length + 2
        have atBit : offset + wire.val <
            (indexedReadRequest shape index.val (List.ofFn literals)).length := by
          simp [indexedReadRequest, offset, actual]
        have sizeBound := readoutLiteralAddress_length_le circuit shape index wire
        have capacity : (offset + wire.val).bits.length + 2 ≤ budget := by
          rw [Nat.add_mul] at fits
          have aPos : 1 ≤ circuit.addressSpace shape.length := by
            unfold ParallelBitCircuit.addressSpace
            omega
          unfold offset
          omega
        change ∃ h : Nat.fromBitsLE (offset + wire.val).bits <
            (indexedReadRequest shape index.val (List.ofFn literals)).length,
          (offset + wire.val).bits.length + 2 ≤ budget ∧ _
        refine ⟨by rw [Nat.fromBitsLE_bits]; exact atBit, capacity, ?_⟩
        have correct := indexedReadRequest_getLiteral shape index.val (List.ofFn literals)
          ⟨wire.val, by simpa⟩
        let word := indexedReadRequest shape index.val (List.ofFn literals)
        have binaryFit : Nat.fromBitsLE (offset + wire.val).bits < word.length := by
          rw [Nat.fromBitsLE_bits]
          exact atBit
        change circuit.parkedReply literals (.read 0 wire stack) =
          [word[Nat.fromBitsLE (offset + wire.val).bits]'binaryFit]
        unfold word
        simp only [Nat.fromBitsLE_bits]
        rw [correct]
        simp [ParallelBitCircuit.parkedReply, actual]
      · rw [readoutAction_padding circuit shape index.val wire stack (Nat.le_of_not_gt actual)]
        simp [ReadoutAction.AnsweredWithin, ParallelBitCircuit.parkedReply, actual]
    | succ layer =>
      have inCircuit : layer < circuit.depth := by
        have := addresses.1
        omega
      let request := ParallelDescriptionQuery.instruction (⟨layer, inCircuit⟩ : Fin circuit.depth)
        wire
      rw [readoutAction_gate circuit shape index.val ⟨layer, inCircuit⟩ wire stack]
      refine ⟨constant * circuit.addressSpace shape.length, ?_, ?_⟩
      · change (pair shape request.code).length + constant * circuit.addressSpace shape.length +
          2 ≤ budget
        have shorter := request.request_length_le shape
        rw [Nat.add_mul] at fits
        have aPos : 1 ≤ circuit.addressSpace shape.length := by
          unfold ParallelBitCircuit.addressSpace
          omega
        omega
      · have good := description request
        simpa [request, ParallelDescriptionQuery.answer, ParallelBitCircuit.parkedReply,
          ParallelBitCircuit.readoutAnswer, inCircuit] using good

end RelativizedClasses
