import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualPacketEval
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordWords

/-! # A virtual packet as a phase of the recursive decoder -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Step a packet without changing the outer phase and record number. -/
noncomputable def virtualPhaseAction {k : ℕ} (M : TM k) (resolve : List Bool → List Bool)
    (frame : List Bool) : List Bool :=
  wrapVirtualPacketAction (replacePhasePayload frame)
    (virtualPacketAction M resolve (phasedRecordPayload frame))

/-- The action performs an indexed read and copies only the saved outer tag. -/
theorem virtualPhaseAction_mem_FP {k : ℕ} (M : TM k) {resolve : List Bool → List Bool}
    (hr : resolve ∈ FP) : virtualPhaseAction M resolve ∈ FP := by
  let action x := virtualPacketAction M resolve (phasedRecordPayload x)
  have ha : action ∈ FP := mem_FP_comp phasedRecordPayload_mem_FP (virtualPacketAction_mem_FP M hr)
  have ht := drop_mem_FP ha (UnaryFn.const 2)
  have hn := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false])
    (replacePhasePayload_mem_FP id_mem_FP ht)
  have hchild := mem_FP_comp ht pairFst_mem_FP
  have hsaved := replacePhasePayload_mem_FP id_mem_FP (mem_FP_comp ht pairSnd_mem_FP)
  have hreq := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true]) (mem_FP_pair hchild hsaved)
  have hend := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false])
    (getBit_mem_FP ha (UnaryFn.const 2))
  refine mem_FP_of_eq
    (FPPred.ite_mem_FP (FPPred.getBit ha (UnaryFn.const 0)) hn
      (FPPred.ite_mem_FP (FPPred.getBit ha (UnaryFn.const 1)) hreq hend)) fun x => ?_
  change _ = wrapVirtualPacketAction (replacePhasePayload x) (action x)
  by_cases h₀ : (action x)[0]?.getD false = true
  · simp [wrapVirtualPacketAction, RecordAction.decode, RecordAction.wrapWorker,
    RecordAction.code, h₀]
  · by_cases h₁ : (action x)[1]?.getD false = true <;>
      simp [wrapVirtualPacketAction, RecordAction.decode, RecordAction.wrapWorker,
        RecordAction.code, h₀, h₁]

/-- Resumption performs the pending machine step and restores the same phase. -/
noncomputable def virtualPhaseResume {k : ℕ} (M : TM k) (request : List Bool) : List Bool :=
  let frame := pairFst request
  let next := virtualPacketResume M (pair (phasedRecordPayload frame) (pairSnd request))
  replacePhasePayload frame next

/-- A saved virtual phase needs one checkable local transition. -/
theorem virtualPhaseResume_mem_FP {k : ℕ} (M : TM k) : virtualPhaseResume M ∈ FP := by
  let input (request : List Bool) := pair (phasedRecordPayload (pairFst request)) (pairSnd request)
  have hframe := mem_FP_comp (f := pairFst) (g := phasedRecordPayload)
    pairFst_mem_FP phasedRecordPayload_mem_FP
  have hp : input ∈ FP := mem_FP_pair hframe pairSnd_mem_FP
  have hnext : (fun request => virtualPacketResume M (input request)) ∈ FP :=
    mem_FP_comp (f := input) (g := virtualPacketResume M) hp (virtualPacketResume_mem_FP M)
  exact replacePhasePayload_mem_FP (Frame := pairFst) pairFst_mem_FP hnext

/-- Phase action packets preserve the same wrap function on children and caller continuations. -/
theorem virtualPhaseAction_spec {k : ℕ} (M : TM k) (resolve : List Bool → List Bool)
    (low high : Bool) (record : ℕ) (packet : List Bool) :
    virtualPhaseAction M resolve (phasedRecordFrame low high record packet) =
      wrapVirtualPacketAction (phasedRecordFrame low high record) (virtualPacketAction M resolve
        packet) := by
  have he : replacePhasePayload (phasedRecordFrame low high record packet) =
      phasedRecordFrame low high record :=
    funext (replacePhasePayload_spec low high record packet)
  rw [virtualPhaseAction, phasedRecordPayload_spec, he]

/-- The pending transition returns to the same phase and record. -/
theorem virtualPhaseResume_spec {k : ℕ} (M : TM k) (low high : Bool)
    (record : ℕ) (packet : List Bool) (bit : Bool) :
    virtualPhaseResume M (pair (phasedRecordFrame low high record packet) [bit]) =
      phasedRecordFrame low high record (virtualPacketResume M (pair packet [bit])) := by
  simp only [virtualPhaseResume, pairFst_pair, pairSnd_pair, phasedRecordPayload_spec,
    replacePhasePayload_spec]

end RelativizedClasses

