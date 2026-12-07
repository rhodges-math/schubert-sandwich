import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadStateEncoding
import Complexitylib.Classes.P.StringAccess

/-! # The descriptor and literal addresses requested by indexed evaluation -/

namespace RelativizedClasses

open Complexity

private def requestedLayerWord (state : List Bool) : List Bool :=
  pairFst (state.drop 1)

private def requestedWireWord (state : List Bool) : List Bool :=
  pairFst (pairSnd (state.drop 1))

/-- Send the layer and wire of a positive-layer request to the connection-description machine. -/
def readoutInstructionRequest (shape state : List Bool) : List Bool :=
  pair shape (true :: pair (binaryAddressPred (requestedLayerWord state)) (requestedWireWord state))

/-- Build the descriptor query without inspecting the literal word. -/
theorem readoutInstructionRequest_mem_FP {shape state : List Bool → List Bool}
    (hs : shape ∈ FP) (ht : state ∈ FP) :
    (fun data => readoutInstructionRequest (shape data) (state data)) ∈ FP := by
  have active := drop_mem_FP ht (UnaryFn.const 1)
  have layer := mem_FP_comp (mem_FP_comp active pairFst_mem_FP) binaryAddressPred_mem_FP
  have wire := mem_FP_comp (mem_FP_comp active pairSnd_mem_FP) pairFst_mem_FP
  exact mem_FP_pair hs (mem_FP_comp (mem_FP_pair layer wire) (Cobham.cons_mem_FP true))

/-- The request sent on a valid state is the addressed gate of its current layer. -/
theorem readoutInstructionRequest_code (shape : List Bool) (circuit : ParallelBitCircuit)
    (layer : Fin circuit.depth) (wire : Fin circuit.width)
    (stack : List (ParallelReadFrame circuit.width)) :
    readoutInstructionRequest shape (.read (layer.val + 1) wire stack : ParallelReadState _).code =
      pair shape (ParallelDescriptionQuery.instruction layer wire).code := by
  simp [readoutInstructionRequest, requestedLayerWord, requestedWireWord,
    ParallelReadState.code, ParallelDescriptionQuery.code, binaryAddressPred_bits]

/-- The zero-layer wire is a literal precisely when it is below the literal count. -/
def requestsLiteral (literalCount state : List Bool) : Prop :=
  Nat.fromBitsLE (requestedWireWord state) < Nat.fromBitsLE literalCount

/-- The literal bound test uses only the binary address and the declared literal count. -/
theorem requestsLiteral_fpPred {literalCount state : List Bool → List Bool}
    (hl : literalCount ∈ FP) (hs : state ∈ FP) :
    FPPred fun data => requestsLiteral (literalCount data) (state data) := by
  have active := drop_mem_FP hs (UnaryFn.const 1)
  have wire := mem_FP_comp (mem_FP_comp active pairSnd_mem_FP) pairFst_mem_FP
  exact binaryAddressLt_fpPred wire hl

/-- A literal request on the initial layer uses the literal-count guard. -/
theorem requestsLiteral_code {width : ℕ} (literalCount : ℕ) (wire : Fin width)
    (stack : List (ParallelReadFrame width)) :
    requestsLiteral literalCount.bits (.read 0 wire stack : ParallelReadState width).code ↔
      wire.val < literalCount := by
  simp [requestsLiteral, requestedWireWord, ParallelReadState.code, Nat.fromBitsLE_bits]

private theorem gate_code_length_le {width : ℕ} (gate : ParallelBitGate width) :
    gate.code.length ≤ 5 + 3 * width.size := by
  cases gate with
  | constant value =>
    simp only [ParallelBitGate.code, List.length_cons, List.length_nil]
    omega
  | copy source | neg source =>
    have h := Nat.size_le_size source.isLt.le
    simp only [ParallelBitGate.code, List.length_append, List.length_cons, List.length_nil,
      Nat.size_eq_bits_len]
    omega
  | conj left right | disj left right =>
    have hleft := Nat.size_le_size left.isLt.le
    have hright := Nat.size_le_size right.isLt.le
    simp only [ParallelBitGate.code, List.length_append, List.length_cons, List.length_nil,
      pair_length, Nat.size_eq_bits_len]
    omega

/-- The request to the descriptor machine fits a constant multiple of one address frame. -/
theorem ParallelDescriptionQuery.request_length_le {circuit : ParallelBitCircuit}
    (shape : List Bool) (query : ParallelDescriptionQuery circuit) :
    (pair shape query.code).length ≤ 5 * circuit.addressSpace shape.length := by
  rw [pair_length]
  cases query with
  | dimensions =>
    simp only [ParallelDescriptionQuery.code, List.length_singleton,
      ParallelBitCircuit.addressSpace]
    omega
  | instruction layer wire =>
    have hLayer := Nat.size_le_size layer.isLt.le
    have hWire := Nat.size_le_size wire.isLt.le
    simp only [ParallelDescriptionQuery.code, List.length_cons, pair_length,
      ParallelBitCircuit.addressSpace, Nat.size_eq_bits_len]
    omega

/-- The descriptor machine's short answer fits one address frame up to a constant factor. -/
theorem ParallelDescriptionQuery.answer_length_le {circuit : ParallelBitCircuit}
    (shape : List Bool) (query : ParallelDescriptionQuery circuit) :
    query.answer.length ≤ 6 * circuit.addressSpace shape.length := by
  cases query with
  | dimensions =>
    have hin := Nat.size_le_size circuit.literalCount_le
    have hout := Nat.size_le_size circuit.resultCount_le
    simp only [ParallelDescriptionQuery.answer, ParallelBitCircuit.dimensions,
      ParallelBitCircuit.addressSpace, pair_length, Nat.size_eq_bits_len]
    omega
  | instruction layer wire =>
    have h := gate_code_length_le (circuit.gate layer wire)
    simp only [ParallelDescriptionQuery.answer, ParallelBitCircuit.addressSpace]
    omega

end RelativizedClasses
