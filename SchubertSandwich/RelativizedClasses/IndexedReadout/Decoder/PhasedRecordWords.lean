import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordController
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordPhases

/-! # Record phases and their decreasing binary index -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Store a phase in two bits followed by the record's binary address and local frame. -/
def phasedRecordFrame (low high : Bool) (record : ℕ) (payload : List Bool) : List Bool :=
  low :: high :: pair record.bits payload

/-- Phase bits are the two least significant bits of the stack order. -/
def phasedRecordIndex (frame : List Bool) : List Bool :=
  frame[0]?.getD false :: frame[1]?.getD false :: pairFst (frame.drop 2)

/-- The packed order agrees with the schedule order and then with the phase number. -/
theorem phasedRecordIndex_spec (low high : Bool) (record : ℕ) (payload : List Bool) :
    Nat.fromBitsLE (phasedRecordIndex (phasedRecordFrame low high record payload)) =
      recordPhaseRank 4 record (low.toNat + 2 * high.toNat) := by
  simp only [phasedRecordFrame, phasedRecordIndex, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.drop_succ_cons, List.drop_zero, pairFst_pair,
    Nat.fromBitsLE_cons, Nat.fromBitsLE_bits, recordPhaseRank]
  cases low <;> cases high <;> simp <;> omega

/-- The local payload is the part of the frame that belongs to a particular phase. -/
def phasedRecordPayload (frame : List Bool) : List Bool :=
  pairSnd (frame.drop 2)

/-- The local payload has no address symbols. -/
theorem phasedRecordPayload_spec (low high : Bool) (record : ℕ) (payload : List Bool) :
    phasedRecordPayload (phasedRecordFrame low high record payload) = payload := by
  simp [phasedRecordPayload, phasedRecordFrame]

/-- Both continuations and first frames can be packed in polynomial time. -/
theorem phasedRecordFrame_mem_FP (low high : Bool) {R : List Bool → ℕ} {P : List Bool → List Bool}
    (hr : (fun x => (R x).bits) ∈ FP) (hp : P ∈ FP) :
    (fun x => phasedRecordFrame low high (R x) (P x)) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [low, high]) (mem_FP_pair hr hp)

/-- The two phase bits and binary record field are readable without expanding the address. -/
theorem phasedRecordIndex_mem_FP : phasedRecordIndex ∈ FP :=
  Cobham.appendFn_mem_FP (getBit_mem_FP id_mem_FP (UnaryFn.const 0))
    (Cobham.appendFn_mem_FP (getBit_mem_FP id_mem_FP (UnaryFn.const 1))
      (mem_FP_comp (drop_mem_FP id_mem_FP (UnaryFn.const 2)) pairFst_mem_FP))

/-- Read the short local payload in polynomial time. -/
theorem phasedRecordPayload_mem_FP : phasedRecordPayload ∈ FP :=
  mem_FP_comp (drop_mem_FP id_mem_FP (UnaryFn.const 2)) pairSnd_mem_FP

/-- Select the phase's action or resumption procedure. -/
def phasedRecordDispatch (p0 p1 p2 p3 : List Bool → List Bool) (frame : List Bool) : List Bool :=
  if frame[1]?.getD false then
    if frame[0]?.getD false then p3 frame else p2 frame
  else if frame[0]?.getD false then p1 frame else p0 frame

/-- Selecting one of four phase procedures preserves polynomial time. -/
theorem phasedRecordDispatch_mem_FP {p0 p1 p2 p3 Frame : List Bool → List Bool}
    (h0 : p0 ∈ FP) (h1 : p1 ∈ FP) (h2 : p2 ∈ FP) (h3 : p3 ∈ FP)
    (hf : Frame ∈ FP) : (fun x => phasedRecordDispatch p0 p1 p2 p3 (Frame x)) ∈ FP :=
  let low := FPPred.getBit hf (UnaryFn.const 0)
  let high := FPPred.getBit hf (UnaryFn.const 1)
  FPPred.ite_mem_FP high (FPPred.ite_mem_FP low (mem_FP_comp hf h3) (mem_FP_comp hf h2))
    (FPPred.ite_mem_FP low (mem_FP_comp hf h1) (mem_FP_comp hf h0))

/-- One constant-size tag selects one local procedure at every well-formed frame. -/
theorem phasedRecordDispatch_spec (p0 p1 p2 p3 : List Bool → List Bool)
    (low high : Bool) (record : ℕ) (payload : List Bool) :
    let frame := phasedRecordFrame low high record payload
    phasedRecordDispatch p0 p1 p2 p3 frame =
      (if high then if low then p3 else p2 else if low then p1 else p0) frame := by
  simp [phasedRecordDispatch, phasedRecordFrame]
  cases low <;> cases high <;> rfl

/-- Replace only the mutable payload of a phased frame. -/
def replacePhasePayload (frame payload : List Bool) : List Bool :=
  frame.take 2 ++ pair (pairFst (frame.drop 2)) payload

/-- A payload replacement preserves the exact phase and record address. -/
theorem replacePhasePayload_spec (low high : Bool) (record : ℕ)
    (old new : List Bool) :
    replacePhasePayload (phasedRecordFrame low high record old) new =
      phasedRecordFrame low high record new := by
  simp [replacePhasePayload, phasedRecordFrame]

/-- The two phase and address fields can be preserved during a local update in polynomial time. -/
theorem replacePhasePayload_mem_FP {Frame Payload : List Bool → List Bool}
    (hf : Frame ∈ FP) (hp : Payload ∈ FP) :
    (fun x => replacePhasePayload (Frame x) (Payload x)) ∈ FP :=
  Cobham.appendFn_mem_FP (take_mem_FP hf (UnaryFn.const 2))
    (mem_FP_pair (mem_FP_comp (drop_mem_FP hf (UnaryFn.const 2)) pairFst_mem_FP) hp)

end RelativizedClasses

