import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualPhaseWords
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordCapped

/-! # Dispatch the four phases and cap the concrete stack machine -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Choose the resumption procedure from the saved frame's tag. -/
def phasedResumeDispatch (r0 r1 r2 r3 : List Bool → List Bool) (request : List Bool) : List Bool :=
  let saved := pairFst request
  if saved[1]?.getD false then
    if saved[0]?.getD false then r3 request else r2 request
  else if saved[0]?.getD false then r1 request else r0 request

/-- Resumption has two fixed tag tests and one polynomial-time branch. -/
theorem phasedResumeDispatch_mem_FP {r0 r1 r2 r3 : List Bool → List Bool}
    (h0 : r0 ∈ FP) (h1 : r1 ∈ FP) (h2 : r2 ∈ FP) (h3 : r3 ∈ FP) :
    phasedResumeDispatch r0 r1 r2 r3 ∈ FP :=
  let low := FPPred.getBit pairFst_mem_FP (UnaryFn.const 0)
  let high := FPPred.getBit pairFst_mem_FP (UnaryFn.const 1)
  FPPred.ite_mem_FP high (FPPred.ite_mem_FP low h3 h2) (FPPred.ite_mem_FP low h1 h0)

/-- Upon receiving a bit, the controller selects the same phase as the saved frame. -/
theorem phasedResumeDispatch_spec (r0 r1 r2 r3 : List Bool → List Bool)
    (low high : Bool) (record : ℕ) (payload : List Bool) (bit : Bool) :
    let request := pair (phasedRecordFrame low high record payload) [bit]
    phasedResumeDispatch r0 r1 r2 r3 request =
      (if high then if low then r3 else r2 else if low then r1 else r0) request := by
  simp only [phasedResumeDispatch, pairFst_pair, phasedRecordFrame, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  cases low <;> cases high <;> rfl

/-- The packed program uses separate phase steps, one common boot, and one numerical index. -/
def phasedRecordProgram (boot : List Bool → List Bool)
    (a0 a1 a2 a3 r0 r1 r2 r3 : List Bool → List Bool) : RecordWordProgram where
  boot := boot
  action := phasedRecordDispatch a0 a1 a2 a3
  index := phasedRecordIndex
  resume := phasedResumeDispatch r0 r1 r2 r3

/-- Normalize the action layout before handing it to the bounded stack machine. -/
def RecordWordProgram.normalized (program : RecordWordProgram) : RecordWordProgram :=
  { program with action := canonicalRecordAction ∘ program.action }

/-- The language of the capped runner is polynomial space on arbitrary words. -/
theorem RecordWordProgram.capped_mem_PSPACE (program : RecordWordProgram) (bound : Polynomial ℕ)
    (hboot : program.boot ∈ FP) (hact : program.action ∈ FP) (hidx : program.index ∈ FP)
    (hres : program.resume ∈ FP) (seedFits : ∀ n, n + 2 ≤ bound.eval n) :
    CappedWordIteration (recordWordRound program.normalized) bound ∈ PSPACE := by
  have ha := mem_FP_comp (f := program.action) (g := canonicalRecordAction) hact
    canonicalRecordAction_mem_FP
  exact cappedWordIteration_mem_PSPACE
    (recordWordRound_mem_FP program.normalized hboot ha hidx hres) bound seedFits

/-- Correctly advised bounded runs of the same total machine return the verified bit. -/
theorem RecordWordProgram.capped_correct (program : RecordWordProgram) (bound : Polynomial ℕ)
    {x start : List Bool} {value : Bool}
    (hboot : program.boot x = true :: start)
    (evaluation : RecordEvaluates program.controller start value)
    (fits : ∀ time, ((program.controller.advance^[time] (.running start [])).code id).length ≤
      bound.eval x.length) :
    x ∈ CappedWordIteration (recordWordRound program.normalized) bound ↔ value = true :=
  recordWordCapped_correct program.controller id program.normalized bound hboot
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) evaluation fits

end RelativizedClasses

