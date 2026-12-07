import SchubertSandwich.Paper.ConditionalEndpointLiteralWorker
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleRecordProgram
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordProgram
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedVirtualPacket

/-! # Stack phases for the endpoint computation and its coefficient reads -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses CircuitIteration PackedOracleTransforms

/-- A membership leaf stores the little-endian address from the coefficient planner. -/
def endpointOracleLeaf (address : List Bool) : List Bool :=
  phasedRecordFrame false false 0 address

/-- The outside membership query is emitted only at an oracle leaf. -/
def endpointStackQuery (frame : List Bool) : List Bool :=
  if frame[0]?.getD false || frame[1]?.getD false then []
  else (phasedRecordPayload frame).reverse

/-- The leaf address is restored from the compact frame. -/
theorem endpointStackQuery_mem_FP : endpointStackQuery ∈ FP := by
  let f := FPPred.getBit id_mem_FP (UnaryFn.const 0)
  let s := FPPred.getBit id_mem_FP (UnaryFn.const 1)
  refine mem_FP_of_eq (FPPred.ite_mem_FP (f.or s) (constFn_mem_FP [])
    (mem_FP_comp phasedRecordPayload_mem_FP reverse_mem_FP)) fun x => ?_
  simp only [endpointStackQuery, Bool.or_eq_true, Function.comp_apply, id_eq]

/-- A virtual elimination read either returns a bit or requests an oracle leaf. -/
def endpointEliminationCall (b : Polynomial ℕ) (arg : List Bool) : List Bool :=
  let plan := endpointLiteralWorker b arg
  if plan[0]?.getD false then true :: endpointOracleLeaf (plan.drop 1)
  else [false, plan[1]?.getD false]

/-- Packaging the planner's output for the stack is polynomial-time. -/
theorem endpointEliminationCall_mem_FP (b : Polynomial ℕ) : endpointEliminationCall b ∈ FP := by
  have plan := endpointLiteralWorker_mem_FP b
  have hleaf := phasedRecordFrame_mem_FP false false (R := fun _ => 0) (constFn_mem_FP [])
    (drop_mem_FP plan (.const 1))
  exact FPPred.ite_mem_FP (FPPred.getBit plan (.const 0))
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hleaf)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (getBit_mem_FP plan (.const 1)))

/-- A polynomial input coefficient is read by Renegar, and a Renegar literal
can make a prefix membership call. Each call goes down one phase. -/
def endpointStack {qeT rootT : ℕ} (b : Polynomial ℕ) (qe : TM qeT) (roots : TM rootT)
    (boot rootLiteral main resumeMain : List Bool → List Bool) : OracleRecordProgram where
  stepOnFalse := phasedRecordProgram boot (fun _ => [false, false, false])
    (virtualPhaseAction qe (endpointEliminationCall b)) (virtualPhaseAction roots rootLiteral)
    main (fun _ => []) (virtualPhaseResume qe) (virtualPhaseResume roots) resumeMain
  actionOnTrue := phasedRecordDispatch (fun _ => [false, false, true])
    (virtualPhaseAction qe (endpointEliminationCall b)) (virtualPhaseAction roots rootLiteral) main
  request := endpointStackQuery

/-- The packed stack controller needs polynomial time between membership transitions. -/
theorem endpointStack_mem_FP {qeT rootT : ℕ} (b : Polynomial ℕ) (qe : TM qeT) (roots : TM rootT)
    {boot rootLiteral main resumeMain : List Bool → List Bool} (hboot : boot ∈ FP)
    (hroot : rootLiteral ∈ FP) (hmain : main ∈ FP) (hresume : resumeMain ∈ FP) :
    let p := endpointStack b qe roots boot rootLiteral main resumeMain
    p.stepOnFalse.boot ∈ FP ∧ p.stepOnFalse.action ∈ FP ∧ p.actionOnTrue ∈ FP ∧
      p.stepOnFalse.index ∈ FP ∧ p.stepOnFalse.resume ∈ FP ∧ p.request ∈ FP := by
  let Q := virtualPhaseAction_mem_FP qe (endpointEliminationCall_mem_FP b)
  let R := virtualPhaseAction_mem_FP roots hroot
  refine ⟨hboot, phasedRecordDispatch_mem_FP (constFn_mem_FP [false, false, false]) Q R hmain
    id_mem_FP, phasedRecordDispatch_mem_FP (constFn_mem_FP [false, false, true]) Q R hmain
      id_mem_FP,
    phasedRecordIndex_mem_FP, phasedResumeDispatch_mem_FP (constFn_mem_FP [])
      (virtualPhaseResume_mem_FP qe) (virtualPhaseResume_mem_FP roots) hresume,
        endpointStackQuery_mem_FP⟩

/-- The record controller may use the raw stored address directly. The empty address
returns zero for any oracle of positive positions. -/
theorem endpointStack_leaf_word {qeT rootT : ℕ} (b : Polynomial ℕ) (qe : TM qeT)
    (roots : TM rootT) (boot rootLiteral main resumeMain : List Bool → List Bool)
    (A : Set ℕ) (positive : 0 ∉ A) (address : List Bool) (width : ℕ)
    (fits : (endpointOracleLeaf address).length ≤ width) : (by
      classical
      let p := (endpointStack b qe roots boot rootLiteral main resumeMain).withOracle A
      exact RecordEvaluatesWithin (controller := p.controller) id width (endpointOracleLeaf address)
        (decide (Nat.fromBitsLE address ∈ A))) := by
  classical
  refine .answer fits ?_
  have query : endpointStackQuery (endpointOracleLeaf address) = address.reverse := by
    simp [endpointStackQuery, endpointOracleLeaf, phasedRecordFrame, phasedRecordPayload]
  have answer : packedReply A address.reverse = decide (Nat.fromBitsLE address ∈ A) := by
    cases address with
    | nil => simp [packedReply, show Nat.fromBitsLE [] = 0 from rfl, positive]
    | cons bit rest => simp [packedReply]
  unfold RecordWordProgram.controller OracleRecordProgram.withOracle
  change RecordAction.decode ((OracleRecordProgram.afterReply
    (endpointStack b qe roots boot rootLiteral main resumeMain)
    (packedReply A (endpointStackQuery (endpointOracleLeaf address)))).action
      (endpointOracleLeaf address)) = _
  rw [query, answer]
  by_cases h : Nat.fromBitsLE address ∈ A <;>
    simp [OracleRecordProgram.afterReply, endpointStack, phasedRecordProgram,
      phasedRecordDispatch, endpointOracleLeaf, phasedRecordFrame, RecordAction.decode, h]

/-- Nonleaf transitions select their ordinary phase and leave the membership tape idle. -/
theorem endpointStack_action {qeT rootT : ℕ} (b : Polynomial ℕ) (qe : TM qeT) (roots : TM rootT)
    (boot rootLiteral main resumeMain : List Bool → List Bool) (A : Set ℕ) (low high : Bool)
    (h : (low || high) = true) (record : ℕ) (payload : List Bool) :
    let p := endpointStack b qe roots boot rootLiteral main resumeMain
    let frame := phasedRecordFrame low high record payload
    (p.withOracle A).action frame =
      if high then if low then main frame else virtualPhaseAction roots rootLiteral frame
      else virtualPhaseAction qe (endpointEliminationCall b) frame := by
  dsimp only
  have idle : endpointStackQuery (phasedRecordFrame low high record payload) = [] := by
    unfold endpointStackQuery
    cases low <;> cases high <;> simp_all [phasedRecordFrame]
  change ((endpointStack b qe roots boot rootLiteral main resumeMain).afterReply
    (packedReply A (endpointStackQuery (phasedRecordFrame low high record payload)))).action _ = _
  rw [idle, show packedReply A [] = false from rfl]
  cases low <;> cases high <;> simp_all [OracleRecordProgram.afterReply, endpointStack,
    phasedRecordProgram, phasedRecordDispatch_spec]

end Sandwich
