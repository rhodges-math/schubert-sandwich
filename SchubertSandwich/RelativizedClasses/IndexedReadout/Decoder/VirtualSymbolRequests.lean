import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.IndexedLiteralTape
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import Complexitylib.Models.TuringMachine.UTM.Encoding

/-! # An indexed input read splits into a small header and a literal request -/

namespace RelativizedClasses

open Complexity LinearProgramming Encodings

/-- Reading a virtual tape either has an immediate value or asks for one literal bit. -/
inductive VirtualSymbolRequest
  | symbol (value : Γ)
  | literal (address : ℕ)

/-- A start marker, a header bit and a trailing blank are read without touching the literal tape. -/
def virtualSymbolRequest (header : List Bool) (length head : ℕ) : VirtualSymbolRequest :=
  if head = 0 then .symbol Γ.start
  else
    let pos := head - 1
    if pos < header.length then .symbol (Γ.ofBool (header[pos]?.getD false))
    else if pos - header.length < length then .literal (pos - header.length)
    else .symbol Γ.blank

/-- Reading a request against the virtual literal function yields the next symbol exactly. -/
theorem virtualSymbolRequest_spec (header : List Bool) {length : ℕ}
    (literal : Fin length → Bool) (head : ℕ) :
    match virtualSymbolRequest header length head with
    | .symbol value => indexedLiteralCells header literal head = value
    | .literal pos => ∃ h : pos < length, indexedLiteralCells header literal head =
        Γ.ofBool (literal ⟨pos, h⟩) := by
  cases head with
  | zero => rfl
  | succ pos =>
    by_cases hHead : pos < header.length
    · simp [virtualSymbolRequest, indexedLiteralCells, hHead]
    · by_cases hLit : pos - header.length < length <;>
        simp [virtualSymbolRequest, indexedLiteralCells, hHead, hLit]

/-- A literal address is tagged separately from the two bits of an immediate tape symbol. -/
def VirtualSymbolRequest.code : VirtualSymbolRequest → List Bool
  | .symbol value => false :: value.encode
  | .literal address => true :: address.bits

/-- The symbol request only compares or subtracts a binary head address and the compact
header length. Materializing the literal tape is unnecessary. -/
theorem virtualSymbolRequest_mem_FP {Header Length Head : List Bool → List Bool}
    (hh : Header ∈ FP) (hl : Length ∈ FP) (ha : Head ∈ FP) :
    (fun x => (virtualSymbolRequest (Header x) (Nat.fromBitsLE (Length x))
      (Nat.fromBitsLE (Head x))).code) ∈ FP := by
  let pos x := Nat.fromBitsLE (Head x) - 1
  let index x := pos x - (Header x).length
  have hp : (fun x => (pos x).bits) ∈ FP :=
    mem_FP_comp ha binaryAddressPred_mem_FP
  have hi : (fun x => (index x).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressSub_mem_FP hp (bits_mem_FP (UnaryFn.length hh))) fun x => ?_
    simp only [Nat.fromBitsLE_bits, index]
  have hhead : FPPred (fun x => pos x < (Header x).length) :=
    (binaryAddressLt_fpPred hp (bits_mem_FP (UnaryFn.length hh))).of_iff fun _ => by
      simp only [Nat.fromBitsLE_bits]
  have hlit : FPPred (fun x => index x < Nat.fromBitsLE (Length x)) :=
    (binaryAddressLt_fpPred hi hl).of_iff fun _ => by
      simp only [Nat.fromBitsLE_bits]
  have hzero : FPPred (fun x => Nat.fromBitsLE (Head x) = 0) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) ha).not.of_iff fun _ => by
      change (¬0 < _) ↔ _
      omega
  have hread := getBit_mem_FP hh (UnaryFn.fromBitsLE_min hp (UnaryFn.length hh))
  have hheader := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) hread
  have hrequest := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hi
  refine mem_FP_of_eq (FPPred.ite_mem_FP hzero (constFn_mem_FP [false, true, true])
    (FPPred.ite_mem_FP hhead hheader
      (FPPred.ite_mem_FP hlit hrequest (constFn_mem_FP [false, true, false])))) fun x => ?_
  unfold virtualSymbolRequest
  by_cases hz : Nat.fromBitsLE (Head x) = 0
  · simp [hz, VirtualSymbolRequest.code, Γ.encode]
  · simp only [ite_eq_right hz]
    change (if pos x < (Header x).length then
        [false, false, (Header x)[min (Nat.fromBitsLE ((pos x).bits)) (Header x).length]?.getD
          false]
      else if index x < Nat.fromBitsLE (Length x) then true :: (index x).bits
      else [false, true, false]) =
        (if pos x < (Header x).length then
          VirtualSymbolRequest.symbol (Γ.ofBool ((Header x)[pos x]?.getD false))
        else if index x < Nat.fromBitsLE (Length x) then VirtualSymbolRequest.literal (index x)
        else VirtualSymbolRequest.symbol Γ.blank).code
    by_cases ht : pos x < (Header x).length
    · simp only [ite_eq_left ht, Nat.fromBitsLE_bits, min_eq_left ht.le,
        VirtualSymbolRequest.code]
      cases (Header x)[pos x]?.getD false <;> rfl
    · simp only [ite_eq_right ht]
      split <;> rfl

end RelativizedClasses
