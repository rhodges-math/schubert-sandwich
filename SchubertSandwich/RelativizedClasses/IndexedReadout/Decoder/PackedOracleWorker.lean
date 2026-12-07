import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.OracleRecordProgram
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordWords

/-! # Suspend a packed oracle program at a recursive membership request -/

noncomputable section

namespace RelativizedClasses

open Complexity CircuitIteration LinearProgramming

/-- The local fields retain the context used by both the caller and its earlier record. -/
def packedOracleWorkerPayload (context word : List Bool) : List Bool := pair context word

/-- A resolved oracle step, or an ordinary step, preserves the caller's outer record. -/
def packedOracleWorkerAdvance (p : OracleRecordProgram) (frame : List Bool) (reply : Bool) :
    List Bool :=
  let payload := phasedRecordPayload frame
  let word := pairSnd payload
  replacePhasePayload frame (packedOracleWorkerPayload (pairFst payload)
    (recordWordRound (p.afterReply reply) word))

/-- Resumption applies the same checked update as the physical round. -/
def packedOracleWorkerResume (p : OracleRecordProgram) (request : List Bool) : List Bool :=
  packedOracleWorkerAdvance p (pairFst request) ((pairSnd request)[0]?.getD false)

/-- An empty query advances locally. A nonempty query opens the earlier record before the
pending update, and a completed subroutine passes its verdict to the caller. -/
def packedOracleWorkerAction (p : OracleRecordProgram) (usable : List Bool → Bool)
    (earlier finish : List Bool → List Bool)
    (frame : List Bool) : List Bool :=
  let payload := phasedRecordPayload frame
  let context := pairFst payload
  let word := pairSnd payload
  if word[0]?.getD false then finish (pair context [word[1]?.getD false])
  else
    let address := p.packedRequest word
    let request := pair context address
    if usable request then false :: true :: pair (earlier request) frame
    else true :: false :: packedOracleWorkerAdvance p frame false

private theorem workerAdvance_mem_FP (p : OracleRecordProgram) {reply : Bool}
    (h : recordWordRound (p.afterReply reply) ∈ FP) :
    (fun frame => packedOracleWorkerAdvance p frame reply) ∈ FP := by
  have data := phasedRecordPayload_mem_FP
  have context := mem_FP_comp data pairFst_mem_FP
  have word := mem_FP_comp data pairSnd_mem_FP
  have step := mem_FP_comp (g := recordWordRound (p.afterReply reply)) word h
  exact replacePhasePayload_mem_FP id_mem_FP (mem_FP_pair context step)

/-- The decoded membership answer chooses one of the two polynomial-time updates. -/
theorem packedOracleWorkerResume_mem_FP (p : OracleRecordProgram)
    (yes : recordWordRound (p.afterReply true) ∈ FP) (no : recordWordRound (p.afterReply false) ∈
      FP) :
    packedOracleWorkerResume p ∈ FP := by
  have ht := mem_FP_comp pairFst_mem_FP (workerAdvance_mem_FP p yes)
  have hf := mem_FP_comp pairFst_mem_FP (workerAdvance_mem_FP p no)
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.getBit pairSnd_mem_FP (.const 0)) ht hf) fun x =>
    ?_
  cases h : (pairSnd x)[0]?.getD false <;> simp [packedOracleWorkerResume, h]

/-- The action performs a polynomial-time transition between calls to earlier records. -/
theorem packedOracleWorkerAction_mem_FP (p : OracleRecordProgram)
    (request : p.request ∈ FP) (no : recordWordRound (p.afterReply false) ∈ FP)
    {usable : List Bool → Bool} (asked : FPPred (fun x => usable x = true))
    {earlier finish : List Bool → List Bool} (he : earlier ∈ FP) (hf : finish ∈ FP) :
    packedOracleWorkerAction p usable earlier finish ∈ FP := by
  let context := mem_FP_comp phasedRecordPayload_mem_FP pairFst_mem_FP
  let word := mem_FP_comp phasedRecordPayload_mem_FP pairSnd_mem_FP
  let address := mem_FP_comp word (p.packedRequest_mem_FP request)
  let done := mem_FP_comp (mem_FP_pair context (getBit_mem_FP word (.const 1))) hf
  let next := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) (workerAdvance_mem_FP p no)
  let packet := mem_FP_pair context address
  let child := mem_FP_comp packet he
  let ask := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true]) (mem_FP_pair child id_mem_FP)
  exact FPPred.ite_mem_FP (FPPred.getBit word (.const 0)) done
    (FPPred.ite_mem_FP (asked.comp packet) ask next)

/-- A returned bit transforms only the saved subroutine word. -/
theorem packedOracleWorkerResume_spec (p : OracleRecordProgram) (low high : Bool) (record : ℕ)
    (context word : List Bool) (reply : Bool) :
    let frame := phasedRecordFrame low high record (packedOracleWorkerPayload context word)
    packedOracleWorkerResume p (pair frame [reply]) = phasedRecordFrame low high record
      (packedOracleWorkerPayload context (recordWordRound (p.afterReply reply) word)) := by
  simp only [packedOracleWorkerResume, packedOracleWorkerAdvance, pairFst_pair, pairSnd_pair,
    List.getElem?_cons_zero, Option.getD_some, phasedRecordPayload_spec, packedOracleWorkerPayload,
    replacePhasePayload_spec]

end RelativizedClasses
