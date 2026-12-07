import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualWorkerView
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordRound

/-! # A virtual machine with a resumable literal query -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Keep the short descriptor with the binary head and writable frame. -/
def packVirtualWorker (header length allowance metadata worker : List Bool) : List Bool :=
  pair (pair header (pair length (pair allowance metadata))) worker

/-- Read the explicit short header. -/
def virtualWorkerHeaderField (packet : List Bool) : List Bool :=
  pairFst (pairFst packet)

/-- Read the binary literal count. -/
def virtualWorkerLengthField (packet : List Bool) : List Bool :=
  pairFst (pairSnd (pairFst packet))

/-- Read the unary writable window allowance. -/
def virtualWorkerAllowanceField (packet : List Bool) : List Bool :=
  pairFst (pairSnd (pairSnd (pairFst packet)))

/-- Read the data passed to the indexed resolver. -/
def virtualWorkerMetadataField (packet : List Bool) : List Bool :=
  pairSnd (pairSnd (pairSnd (pairFst packet)))

private theorem virtualWorkerHeaderField_mem_FP : virtualWorkerHeaderField ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairFst_mem_FP

private theorem virtualWorkerLengthField_mem_FP : virtualWorkerLengthField ∈ FP :=
  mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairFst_mem_FP

private theorem virtualWorkerAllowanceField_mem_FP : virtualWorkerAllowanceField ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
    pairFst_mem_FP

private theorem virtualWorkerMetadataField_mem_FP : virtualWorkerMetadataField ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
    pairSnd_mem_FP

/-- After obtaining one symbol, use the transition on the bounded machine frame. -/
noncomputable def virtualPacketAdvance {k : ℕ} (M : TM k) (packet symbol : List Bool) : List Bool :=
  pair (pairFst packet)
    (virtualWorkerStep M ((virtualWorkerAllowanceField packet).length + 3) symbol (pairSnd packet))

/-- The machine frame can be updated in polynomial time from the two symbol bits. -/
theorem virtualPacketAdvance_mem_FP {k : ℕ} (M : TM k) {P S : List Bool → List Bool}
    (hp : P ∈ FP) (hs : S ∈ FP) : (fun x => virtualPacketAdvance M (P x) (S x)) ∈ FP := by
  have ha := UnaryFn.length (mem_FP_comp hp virtualWorkerAllowanceField_mem_FP)
  exact mem_FP_pair (mem_FP_comp hp pairFst_mem_FP)
    (virtualWorkerStep_mem_FP M (ha.add (UnaryFn.const 3)) hs (mem_FP_comp hp pairSnd_mem_FP)
      (fun _ => by omega))

/-- A literal resolver returns an immediate bit under a false tag, or a child frame under a
true tag. The latter leaves the entire caller at its current transition. -/
noncomputable def virtualPacketAction {k : ℕ} (M : TM k)
    (resolve : List Bool → List Bool) (packet : List Bool) : List Bool :=
  let view := virtualWorkerView M (virtualWorkerHeaderField packet)
    (virtualWorkerLengthField packet) (pairSnd packet)
  if view[0]?.getD false then [false, false, view[1]?.getD false]
  else if view[1]?.getD false then
    let response := resolve (pair (virtualWorkerMetadataField packet) (view.drop 2))
    if response[0]?.getD false then false :: true :: pair (response.drop 1) packet
    else true :: false :: virtualPacketAdvance M packet [false, response[1]?.getD false]
  else true :: false :: virtualPacketAdvance M packet (view.drop 2)

/-- The next action takes polynomial time once the local resolver's address dispatch does. -/
theorem virtualPacketAction_mem_FP {k : ℕ} (M : TM k) {resolve : List Bool → List Bool}
    (hr : resolve ∈ FP) : virtualPacketAction M resolve ∈ FP := by
  have hv := virtualWorkerView_mem_FP M virtualWorkerHeaderField_mem_FP
    virtualWorkerLengthField_mem_FP pairSnd_mem_FP
  have h0 := FPPred.getBit hv (UnaryFn.const 0)
  have h1 := FPPred.getBit hv (UnaryFn.const 1)
  have h2 := drop_mem_FP hv (UnaryFn.const 2)
  have hresponse := mem_FP_comp (mem_FP_pair virtualWorkerMetadataField_mem_FP h2) hr
  have htag := FPPred.getBit hresponse (UnaryFn.const 0)
  have hfinish := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false])
    (getBit_mem_FP hv (UnaryFn.const 1))
  have hchild := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true])
    (mem_FP_pair (drop_mem_FP hresponse (UnaryFn.const 1)) id_mem_FP)
  have hsym := Cobham.appendFn_mem_FP (constFn_mem_FP [false])
    (getBit_mem_FP hresponse (UnaryFn.const 1))
  have hcont := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false])
    (virtualPacketAdvance_mem_FP M id_mem_FP hsym)
  have hheader := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false])
    (virtualPacketAdvance_mem_FP M id_mem_FP h2)
  exact FPPred.ite_mem_FP h0 hfinish (FPPred.ite_mem_FP h1 (FPPred.ite_mem_FP htag hchild
    hcont) hheader)

/-- Restoring an earlier bit completes the pending input transition in the saved machine. -/
noncomputable def virtualPacketResume {k : ℕ} (M : TM k) (resumePacket : List Bool) : List Bool :=
  virtualPacketAdvance M (pairFst resumePacket) [false, (pairSnd resumePacket)[0]?.getD false]

/-- The caller's saved transition is itself a bounded machine step. -/
theorem virtualPacketResume_mem_FP {k : ℕ} (M : TM k) : virtualPacketResume M ∈ FP :=
  virtualPacketAdvance_mem_FP M pairFst_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false])
      (getBit_mem_FP pairSnd_mem_FP (UnaryFn.const 0)))

end RelativizedClasses
