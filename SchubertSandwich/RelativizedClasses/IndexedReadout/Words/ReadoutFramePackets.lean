import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutRequestWords
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutWordStep
import Complexitylib.Classes.P.NatCodes

/-! # Compact packets for the indexed-readout controller -/

namespace RelativizedClasses

open Complexity

/-- The shape is the first field of the compact header. -/
def readoutDimensionsRequest (header : List Bool) : List Bool :=
  pair (pairFst header) [false]

/-- Extracting a dimensions request from the header takes polynomial time. -/
theorem readoutDimensionsRequest_mem_FP : readoutDimensionsRequest ∈ FP :=
  mem_FP_pair pairFst_mem_FP (constFn_mem_FP [false])

/-- The frame holds the shape, the circuit dimensions, the literal offset, and the active word. -/
def prepareReadoutFrame (header dimensions : List Bool) : List Bool :=
  let depth := pairFst (pairSnd (pairSnd dimensions))
  let offset := (2 * header.length + 2).bits
  let state := false :: pair depth (pair (pairSnd header) [])
  pair (pair (pairFst header) (pair dimensions offset)) state

/-- Packing the shape, dimensions, offset, and first action takes polynomial time. -/
theorem prepareReadoutFrame_mem_FP :
    (fun packet => prepareReadoutFrame (pairFst packet) (pairSnd packet)) ∈ FP := by
  let h := pairFst_mem_FP
  let d := pairSnd_mem_FP
  have shape := mem_FP_comp h pairFst_mem_FP
  have output := mem_FP_comp h pairSnd_mem_FP
  have depth := mem_FP_comp (mem_FP_comp (mem_FP_comp d pairSnd_mem_FP) pairSnd_mem_FP)
    pairFst_mem_FP
  have offset := bits_mem_FP (((UnaryFn.const 2).mul (UnaryFn.length h)).add (UnaryFn.const 2))
  have state := mem_FP_comp (mem_FP_pair depth (mem_FP_pair output (constFn_mem_FP [])))
    (Cobham.cons_mem_FP false)
  exact mem_FP_pair (mem_FP_pair shape (mem_FP_pair d offset)) state

/-- The initial frame contains the typed circuit output request and an empty stack. -/
theorem prepareReadoutFrame_code (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) :
    prepareReadoutFrame (pair shape index.val.bits) circuit.dimensions =
      pair
        (pair shape (pair circuit.dimensions (2 * (pair shape index.val.bits).length + 2).bits))
        ((.read circuit.depth (Fin.castLE circuit.resultCount_le index) [] :
          ParallelReadState circuit.width).code) := by
  simp [prepareReadoutFrame, ParallelBitCircuit.dimensions, ParallelReadState.code,
    parallelStackCode]

/-- A compact controller frame differs from its successor only in the active word. -/
def advanceReadoutFrame (frame answer : List Bool) : List Bool :=
  pair (pairFst frame) (indexedReadoutWordStep (pairSnd frame) answer)

/-- Updating a packed frame from its reply takes polynomial time. -/
theorem advanceReadoutFrame_mem_FP :
    (fun packet => advanceReadoutFrame (pairFst packet) (pairSnd packet)) ∈ FP := by
  have state := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  exact mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (indexedReadoutWordStep_mem_FP state pairSnd_mem_FP)

/-- A typed circuit step changes the encoded state and preserves its environment. -/
theorem advanceReadoutFrame_code {circuit : ParallelBitCircuit} (environment : List Bool)
    (literals : Fin circuit.literalCount → Bool) {old next : ParallelReadState circuit.width}
    (step : circuit.readStep literals old = some next) :
    advanceReadoutFrame (pair environment old.code) (circuit.readoutAnswer literals old) =
      pair environment next.code := by
  simp [advanceReadoutFrame, indexedReadoutWordStep_eq step]

/-- The instruction query uses the shape in the frame and its current wire request. -/
def readoutFrameInstruction (frame : List Bool) : List Bool :=
  readoutInstructionRequest (pairFst (pairFst frame)) (pairSnd frame)

/-- Extracting the description request from a frame takes polynomial time. -/
theorem readoutFrameInstruction_mem_FP : readoutFrameInstruction ∈ FP :=
  readoutInstructionRequest_mem_FP (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP

/-- Test whether the current zero-layer request is among the literals. -/
def readoutFrameRequestsLiteral (frame : List Bool) : Prop :=
  requestsLiteral (pairFst (pairFst (pairSnd (pairFst frame)))) (pairSnd frame)

/-- Testing whether a request addresses the input bits takes polynomial time. -/
theorem readoutFrameRequestsLiteral_fpPred : FPPred readoutFrameRequestsLiteral := by
  have dimensions := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP
  exact requestsLiteral_fpPred (mem_FP_comp dimensions pairFst_mem_FP) pairSnd_mem_FP

/-- The tape address of an input literal, including the paired header. -/
def readoutFrameLiteralAddress (frame : List Bool) : List Bool :=
  let offset := pairSnd (pairSnd (pairFst frame))
  let address := pairFst (pairSnd ((pairSnd frame).drop 1))
  (Nat.fromBitsLE offset + Nat.fromBitsLE address).bits

/-- Adding the header offset to a requested wire takes polynomial time. -/
theorem readoutFrameLiteralAddress_mem_FP : readoutFrameLiteralAddress ∈ FP := by
  have offset := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  have active := drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1)
  have address := mem_FP_comp (mem_FP_comp active pairSnd_mem_FP) pairFst_mem_FP
  exact binaryAddressAdd_mem_FP offset address

/-- A layer-zero input request decodes to the header offset plus the wire. -/
theorem readoutFrameLiteralAddress_code {width : ℕ} (shape dimensions : List Bool)
    (offset : ℕ) (wire : Fin width) (stack : List (ParallelReadFrame width)) :
    readoutFrameLiteralAddress
      (pair (pair shape (pair dimensions offset.bits))
        ((.read 0 wire stack : ParallelReadState width).code)) =
      (offset + wire.val).bits := by
  simp [readoutFrameLiteralAddress, ParallelReadState.code, Nat.fromBitsLE_bits]

/-- Literal addresses include a prefix whose length depends only on the compact header. -/
theorem indexedReadRequest_getLiteral
    (shape : List Bool) (index : ℕ) (literals : List Bool) (address : Fin literals.length) :
    (indexedReadRequest shape index literals)[2 * (pair shape index.bits).length + 2 +
      address.val]'(by simp [indexedReadRequest]) =
      literals[address.val] := by
  let header := pair shape index.bits
  change (delimit header ++ literals)[2 * header.length + 2 + address.val] = _
  have extent := delimit_length header
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

end RelativizedClasses
