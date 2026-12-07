import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutFramePackets

/-! # Dispatching a compact indexed-readout frame -/

namespace RelativizedClasses

open Complexity

/-- Encode the four choices so a controller needs only two bits to choose a subroutine. -/
inductive ReadoutAction
  | returned (bit : Bool)
  | internal
  | descriptor (request : List Bool)
  | literal (address : List Bool)

/-- Leave a terminal verdict or the selected subroutine packet after the common two-bit tag. -/
def ReadoutAction.code : ReadoutAction → List Bool
  | .returned bit => [true, true, bit]
  | .internal => [true, false]
  | .descriptor request => [false, true] ++ request
  | .literal address => [false, false] ++ address

private instance (frame : List Bool) : Decidable (readoutFrameRequestsLiteral frame) := by
  unfold readoutFrameRequestsLiteral requestsLiteral
  infer_instance

/-- The only operations needing an external callback are an addressed gate or an input bit. -/
def readoutAction (frame : List Bool) : ReadoutAction :=
  let state := pairSnd frame
  if finalReadoutWord state then .returned (state[1]?.getD false)
  else if state[0]?.getD false then .internal
  else if (pairFst (state.drop 1)).isEmpty then
    if readoutFrameRequestsLiteral frame then .literal (readoutFrameLiteralAddress frame)
    else .internal
  else .descriptor (readoutFrameInstruction frame)

private theorem empty_test {f : List Bool → List Bool} (hf : f ∈ FP) :
    FPPred fun word => (f word).isEmpty = true :=
  (FPPred.eq (UnaryFn.length hf) (UnaryFn.const 0)).of_iff fun _ =>
    List.isEmpty_iff_length_eq_zero.symm

/-- The dispatch tag and its compact request are polynomial-time functions of the frame. -/
theorem readoutActionCode_mem_FP : (fun frame => (readoutAction frame).code) ∈ FP := by
  let state := pairSnd_mem_FP
  have returnedBit := FPPred.getBit state (UnaryFn.const 1)
  have tagged := FPPred.getBit state (UnaryFn.const 0)
  have terminal := (tagged.and (FPPred.eq (UnaryFn.length state) (UnaryFn.const 2))).of_iff
    (q := fun frame => finalReadoutWord (pairSnd frame) = true) (fun frame => by
      simp [finalReadoutWord, Bool.and_eq_true])
  have level := empty_test (mem_FP_comp (drop_mem_FP state (UnaryFn.const 1)) pairFst_mem_FP)
  have finalCode : (fun frame => [true, true, (pairSnd frame)[1]?.getD false]) ∈ FP := by
    apply Cobham.appendFn_mem_FP (constFn_mem_FP [true, true])
    exact mem_FP_of_eq returnedBit.flag_mem_FP (fun frame => by
      cases (pairSnd frame)[1]?.getD false <;> simp)
  have internalCode := constFn_mem_FP [true, false]
  have gateCode := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true])
    readoutFrameInstruction_mem_FP
  have literalCode := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false])
    readoutFrameLiteralAddress_mem_FP
  have code := terminal.ite_mem_FP finalCode
    (tagged.ite_mem_FP internalCode
      (level.ite_mem_FP (readoutFrameRequestsLiteral_fpPred.ite_mem_FP literalCode internalCode)
        gateCode))
  exact mem_FP_of_eq code fun frame => by
    simp only [readoutAction, Function.comp_apply]
    split_ifs <;> rfl

/-- Readout environment independent of the active state. -/
def readoutEnvironment (circuit : ParallelBitCircuit) (shape : List Bool) (index : ℕ) :
    List Bool :=
  pair shape (pair circuit.dimensions (2 * (pair shape index.bits).length + 2).bits)

/-- A waiting frame requires no external reply. -/
theorem readoutAction_pending (environment : List Bool) (width : ℕ) (bit : Bool)
    (frame : ParallelReadFrame width) (stack : List (ParallelReadFrame width)) :
    readoutAction (pair environment ((.ret bit (frame :: stack) : ParallelReadState width).code)) =
      .internal := by
  simp [readoutAction, ParallelReadState.code, parallelStackCode_cons, finalReadoutWord]

/-- An input wire calls for the corresponding offset-adjusted bit. -/
theorem readoutAction_literal (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : ℕ) (wire : Fin circuit.width) (stack : List (ParallelReadFrame circuit.width))
    (actual : wire.val < circuit.literalCount) :
    readoutAction (pair (readoutEnvironment circuit shape index)
      ((.read 0 wire stack : ParallelReadState circuit.width).code)) =
      .literal ( (2 * (pair shape index.bits).length + 2 + wire.val).bits ) := by
  let frame := pair (readoutEnvironment circuit shape index)
    ((.read 0 wire stack : ParallelReadState circuit.width).code)
  have guard : readoutFrameRequestsLiteral frame := by
    unfold readoutFrameRequestsLiteral
    simp only [frame, readoutEnvironment, ParallelBitCircuit.dimensions, pairFst_pair, pairSnd_pair]
    exact (requestsLiteral_code circuit.literalCount wire stack).mpr actual
  change readoutAction frame = _
  unfold readoutAction
  simp only [frame, pairSnd_pair, ParallelReadState.code, finalReadoutWord, List.getElem?_cons_zero,
    Option.getD_some, Bool.false_and, Bool.false_eq_true, ite_false, List.drop_succ_cons,
    List.drop_zero, pairFst_pair, show (Nat.bits 0).isEmpty = true from rfl, ite_true]
  change (if readoutFrameRequestsLiteral frame then
    ReadoutAction.literal (readoutFrameLiteralAddress frame) else ReadoutAction.internal) = _
  rw [ite_eq_left guard]
  exact congrArg ReadoutAction.literal (readoutFrameLiteralAddress_code shape circuit.dimensions
    (2 * (pair shape index.bits).length + 2) wire stack)

/-- A padding wire requires no external reply. -/
theorem readoutAction_padding (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : ℕ) (wire : Fin circuit.width) (stack : List (ParallelReadFrame circuit.width))
    (padding : circuit.literalCount ≤ wire.val) :
    readoutAction (pair (readoutEnvironment circuit shape index)
      ((.read 0 wire stack : ParallelReadState circuit.width).code)) = .internal := by
  let frame := pair (readoutEnvironment circuit shape index)
    ((.read 0 wire stack : ParallelReadState circuit.width).code)
  have guard : ¬ readoutFrameRequestsLiteral frame := by
    unfold readoutFrameRequestsLiteral
    simp only [frame, readoutEnvironment, ParallelBitCircuit.dimensions, pairFst_pair, pairSnd_pair]
    exact mt (requestsLiteral_code circuit.literalCount wire stack).mp (Nat.not_lt.mpr padding)
  change readoutAction frame = _
  unfold readoutAction
  simp only [frame, pairSnd_pair, ParallelReadState.code, finalReadoutWord, List.getElem?_cons_zero,
    Option.getD_some, Bool.false_and, Bool.false_eq_true, ite_false, List.drop_succ_cons,
    List.drop_zero, pairFst_pair, show (Nat.bits 0).isEmpty = true from rfl, ite_true]
  exact ite_eq_right guard

/-- An internal gate calls for its encoded instruction. -/
theorem readoutAction_gate (circuit : ParallelBitCircuit) (shape : List Bool) (index : ℕ)
    (layer : Fin circuit.depth) (wire : Fin circuit.width)
    (stack : List (ParallelReadFrame circuit.width)) :
    readoutAction (pair (readoutEnvironment circuit shape index)
      ((.read (layer.val + 1) wire stack : ParallelReadState circuit.width).code)) =
      .descriptor (pair shape (ParallelDescriptionQuery.instruction layer wire).code) := by
  have nonzero : (layer.val + 1).bits.isEmpty = false := by
    apply Bool.eq_false_of_not_eq_true
    intro empty
    have size0 : (layer.val + 1).size = 0 := by
      rw [← Nat.size_eq_bits_len]
      exact List.isEmpty_iff_length_eq_zero.mp empty
    exact Nat.succ_ne_zero _ (Nat.size_eq_zero.mp size0)
  unfold readoutAction
  simp only [pairSnd_pair, ParallelReadState.code, finalReadoutWord, List.getElem?_cons_zero,
    Option.getD_some, Bool.false_and, Bool.false_eq_true, ite_false, List.drop_succ_cons,
    List.drop_zero, pairFst_pair, nonzero]
  unfold readoutFrameInstruction readoutEnvironment
  rw [pairFst_pair, pairFst_pair, pairSnd_pair]
  exact congrArg ReadoutAction.descriptor
    (readoutInstructionRequest_code shape circuit layer wire stack)

end RelativizedClasses
