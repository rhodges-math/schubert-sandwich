import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutDispatch
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.IndexedReadoutExecution

/-! # Address bounds for one indexed-readout scratch frame -/

namespace RelativizedClasses

open Complexity

/-- Reserve an address frame per layer of depth-first evaluation. -/
def readoutWorkspaceScale (circuit : ParallelBitCircuit) (shape : List Bool) : ℕ :=
  (circuit.depth + 1) * circuit.addressSpace shape.length

private theorem address_scale_le (circuit : ParallelBitCircuit) (shape : List Bool) :
    circuit.addressSpace shape.length ≤ readoutWorkspaceScale circuit shape := by
  unfold readoutWorkspaceScale
  exact Nat.le_mul_of_pos_left _ (by omega)

private theorem size_le_value (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem header_length_le (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) :
    (pair shape index.val.bits).length ≤ 3 * circuit.addressSpace shape.length := by
  have width := Nat.size_le_size (index.isLt.le.trans circuit.resultCount_le)
  simp only [pair_length, Nat.size_eq_bits_len, ParallelBitCircuit.addressSpace]
  omega

/-- The fixed part of a frame is linear in the address length. -/
theorem readoutEnvironment_length_le (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) :
    (readoutEnvironment circuit shape index.val).length ≤
      25 * circuit.addressSpace shape.length := by
  have headers := header_length_le circuit shape index
  have dimensions :=
    (ParallelDescriptionQuery.dimensions (circuit := circuit)).answer_length_le shape
  change circuit.dimensions.length ≤ _ at dimensions
  let offset := 2 * (pair shape index.val.bits).length + 2
  have offsetFits : offset.bits.length ≤ 8 * circuit.addressSpace shape.length := by
    rw [Nat.size_eq_bits_len]
    have leverage := size_le_value offset
    have positive : 1 ≤ circuit.addressSpace shape.length := by
      unfold ParallelBitCircuit.addressSpace
      omega
    unfold offset at *
    omega
  have shapeFits : shape.length + 1 ≤ circuit.addressSpace shape.length := by
    unfold ParallelBitCircuit.addressSpace
    omega
  change (pair shape (pair circuit.dimensions offset.bits)).length ≤ _
  rw [pair_length, pair_length]
  omega

/-- The full frame is bounded by the current stack code and its fixed environment. -/
theorem readoutFrame_length_le (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) (state : ParallelReadState circuit.width)
    (active : state.code.length ≤ 12 * readoutWorkspaceScale circuit shape) :
    (pair (readoutEnvironment circuit shape index.val) state.code).length ≤
      64 * readoutWorkspaceScale circuit shape := by
  have environment := readoutEnvironment_length_le circuit shape index
  have scale := address_scale_le circuit shape
  have positive : 1 ≤ circuit.addressSpace shape.length := by
    unfold ParallelBitCircuit.addressSpace
    omega
  simp only [pair_length]
  omega

/-- An offset-adjusted input address has linear binary length. -/
theorem readoutLiteralAddress_length_le (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) (wire : Fin circuit.width) :
    (2 * (pair shape index.val.bits).length + 2 + wire.val).bits.length ≤
      10 * circuit.addressSpace shape.length := by
  let offset := 2 * (pair shape index.val.bits).length + 2
  have headers := header_length_le circuit shape index
  have offsets := size_le_value offset
  have wires := Nat.size_le_size wire.isLt.le
  have addition : (offset + wire.val).size ≤ offset.size + wire.val.size + 1 := by
    have ox : offset < 2 ^ (offset.size + wire.val.size) :=
      (Nat.lt_size_self offset).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have wx : wire.val < 2 ^ (offset.size + wire.val.size) :=
      (Nat.lt_size_self wire.val).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    apply Nat.size_le.mpr
    rw [pow_succ]
    omega
  simp only [Nat.size_eq_bits_len]
  change (offset + wire.val).size ≤ _
  unfold offset at *
  unfold ParallelBitCircuit.addressSpace at *
  omega

/-- Decode the address scale from the lengths and binary depth field in the header. -/
def readoutCapacityScale (header dimensions : List Bool) : ℕ :=
  let depth := pairFst (pairSnd (pairSnd dimensions))
  let width := pairSnd (pairSnd (pairSnd dimensions))
  (Nat.fromBitsLE depth + 1) * (1 + (pairFst header).length + depth.length + width.length)

/-- The binary reset scale is the product of layer count and address length. -/
theorem readoutCapacityScale_code (circuit : ParallelBitCircuit) (shape : List Bool) (index : ℕ) :
    readoutCapacityScale (pair shape index.bits) circuit.dimensions =
      readoutWorkspaceScale circuit shape := by
  simp [readoutCapacityScale, readoutWorkspaceScale, ParallelBitCircuit.dimensions,
    ParallelBitCircuit.addressSpace, Nat.fromBitsLE_bits, Nat.size_eq_bits_len]

/-- Computing the register capacity in binary does not write the depth in unary. -/
theorem readoutCapacityScale_mem_FP :
    (fun packet => (readoutCapacityScale (pairFst packet) (pairSnd packet)).bits) ∈ FP := by
  let rest := mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  have shape := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have depth := mem_FP_comp rest pairFst_mem_FP
  have width := mem_FP_comp rest pairSnd_mem_FP
  have depth1 := binaryAddressAdd_mem_FP depth (constFn_mem_FP ((1 : ℕ).bits))
  have addr := bits_mem_FP ((((UnaryFn.const 1).add (UnaryFn.length shape)).add
    (UnaryFn.length depth)).add (UnaryFn.length width))
  refine mem_FP_of_eq (binaryAddressMul_mem_FP depth1 addr) fun packet => ?_
  simp [readoutCapacityScale, Nat.fromBitsLE_bits, Function.comp_def,
    show Nat.fromBitsLE [true] = 1 from rfl]

end RelativizedClasses
