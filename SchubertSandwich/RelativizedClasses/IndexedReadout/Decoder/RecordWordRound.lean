import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordStack
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic

/-! # Packed steps for a recursive indexed word controller -/

namespace RelativizedClasses

open Complexity CircuitIteration LinearProgramming

/-- The local packed subroutines of an indexed record computation. -/
structure RecordWordProgram where
  /-- The first frame carries a true tag. Invalid requests carry a false tag. -/
  boot : List Bool → List Bool
  /-- The next, request, or bit-return packet from the active frame. -/
  action : List Bool → List Bool
  /-- The binary schedule index of a frame. -/
  index : List Bool → List Bool
  /-- Resume from a pair of the saved frame and the returned bit. -/
  resume : List Bool → List Bool

/-- Encode suspended frames in order, with one delimiter per frame. -/
def recordStackBody {Frame : Type} (code : Frame → List Bool) : List Frame → List Bool
  | [] => []
  | x :: xs => pair (code x) (recordStackBody code xs)

/-- The two leading zeroes mark a live packed state. -/
def pendingRecordWord (body : List Bool) : List Bool := false :: false :: body

/-- A halted answer and a live stack each have a standard word representation. -/
def RecordStack.code {Frame : Type} (code : Frame → List Bool) :
    RecordStack Frame → List Bool
  | .finished value => finalWord value
  | .running active saved => pendingRecordWord (recordStackBody code (active :: saved))

/-- Code one of the three possible actions, with the saved continuation following a child. -/
def RecordAction.code {Frame : Type} (code : Frame → List Bool) :
    RecordAction Frame → List Bool
  | .answer bit => [false, false, bit]
  | .next frame => true :: false :: code frame
  | .request child saved => false :: true :: pair (code child) (code saved)

/-- Advance a packed stack from a serialized local action. -/
def dispatchRecordWord (program : RecordWordProgram) (packet parents : List Bool) : List Bool :=
  if packet[0]?.getD false then pendingRecordWord (pair (packet.drop 2) parents)
  else if packet[1]?.getD false then
    let child := pairFst (packet.drop 2)
    let saved := pairSnd (packet.drop 2)
    if Nat.fromBitsLE (program.index child) < Nat.fromBitsLE (program.index saved) then
      pendingRecordWord (pair child (pair saved parents))
    else finalWord false
  else
    let result := packet[2]?.getD false
    if parents = [] then finalWord result
    else pendingRecordWord (pair (program.resume (pair (pairFst parents) [result]))
      (pairSnd parents))

/-- Enter a packed execution, run one local step, or preserve its final verdict. -/
def recordWordRound (program : RecordWordProgram) (word : List Bool) : List Bool :=
  if word[0]?.getD false then word
  else if word[1]?.getD false then
    let entry := program.boot (word.drop 2)
    if entry[0]?.getD false then pendingRecordWord (pair (entry.drop 1) [])
    else finalWord false
  else
    let body := word.drop 2
    dispatchRecordWord program (program.action (pairFst body)) (pairSnd body)

/-- A live packet adds a constant-sized continuation tag to a polynomial-time word. -/
theorem pendingRecordWord_mem_FP {body : List Bool → List Bool} (h : body ∈ FP) :
    (fun z => pendingRecordWord (body z)) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) h

private theorem finalWord_mem_FP {O : List Bool → Bool} (h : (fun z => [O z]) ∈ FP) :
    (fun z => finalWord (O z)) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true]) h

/-- The packed action uses a fixed number of field reads, tests and concatenations. -/
theorem dispatchRecordWord_mem_FP (program : RecordWordProgram)
    (hindex : program.index ∈ FP) (hresume : program.resume ∈ FP)
    {Packet Parents : List Bool → List Bool} (hp : Packet ∈ FP) (hs : Parents ∈ FP) :
    (fun z => dispatchRecordWord program (Packet z) (Parents z)) ∈ FP := by
  have htail := drop_mem_FP hp (UnaryFn.const 2)
  have hchild := mem_FP_comp htail pairFst_mem_FP
  have hsaved := mem_FP_comp htail pairSnd_mem_FP
  have horder := binaryAddressLt_fpPred (mem_FP_comp hchild hindex) (mem_FP_comp hsaved hindex)
  have hcall := pendingRecordWord_mem_FP (mem_FP_pair hchild (mem_FP_pair hsaved hs))
  have hbit := getBit_mem_FP hp (UnaryFn.const 2)
  have hparent := mem_FP_comp hs pairFst_mem_FP
  have hrest := mem_FP_comp hs pairSnd_mem_FP
  have ht := mem_FP_comp (mem_FP_pair hparent hbit) hresume
  have hreturn := FPPred.ite_mem_FP (FPPred.eqString hs (constFn_mem_FP []))
    (finalWord_mem_FP hbit) (pendingRecordWord_mem_FP (mem_FP_pair ht hrest))
  exact FPPred.ite_mem_FP (FPPred.getBit hp (UnaryFn.const 0))
    (pendingRecordWord_mem_FP (mem_FP_pair htail hs))
    (FPPred.ite_mem_FP (FPPred.getBit hp (UnaryFn.const 1))
      (FPPred.ite_mem_FP horder hcall (constFn_mem_FP (finalWord false))) hreturn)

/-- Polynomial-time local subroutines yield a polynomial-time packed stack step. -/
theorem recordWordRound_mem_FP (program : RecordWordProgram)
    (hboot : program.boot ∈ FP) (haction : program.action ∈ FP) (hindex : program.index ∈ FP)
    (hresume : program.resume ∈ FP) : recordWordRound program ∈ FP := by
  have htail := drop_mem_FP id_mem_FP (UnaryFn.const 2)
  have hentry := mem_FP_comp htail hboot
  have hpacked := pendingRecordWord_mem_FP
    (mem_FP_pair (drop_mem_FP hentry (UnaryFn.const 1)) (constFn_mem_FP []))
  have hseed := FPPred.ite_mem_FP (FPPred.getBit hentry (UnaryFn.const 0))
    hpacked (constFn_mem_FP (finalWord false))
  have hbody := dispatchRecordWord_mem_FP program hindex hresume
    (mem_FP_comp (mem_FP_comp htail pairFst_mem_FP) haction)
    (mem_FP_comp htail pairSnd_mem_FP)
  exact FPPred.ite_mem_FP (FPPred.getBit id_mem_FP (UnaryFn.const 0)) id_mem_FP
    (FPPred.ite_mem_FP (FPPred.getBit id_mem_FP (UnaryFn.const 1)) hseed hbody)

end RelativizedClasses
