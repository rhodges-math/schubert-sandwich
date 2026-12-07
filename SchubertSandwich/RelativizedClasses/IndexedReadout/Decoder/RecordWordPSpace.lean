import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordFirstFinish

/-! # A polynomial-space machine for packed earlier-record executions -/

namespace RelativizedClasses

open Complexity CircuitIteration Function

variable {Frame : Type} (controller : RecordController Frame) (frameCode : Frame → List Bool)
  (program : RecordWordProgram)

/-- Every bounded execution by the packed recursion controller is a polynomial-space decision
computation. A checked boot decoder can reject malformed inputs before any record is run. -/
theorem recordWordRunner_mem_PSPACE (language : Language) (lengthBound : Polynomial ℕ)
    (hboot : program.boot ∈ FP) (haction : program.action ∈ FP) (hindex : program.index ∈ FP)
    (hresume : program.resume ∈ FP)
    (hAct : ∀ frame, program.action (frameCode frame) = (controller.localAction frame).code
      frameCode)
    (hIdx : ∀ frame, Nat.fromBitsLE (program.index (frameCode frame)) = controller.index frame)
    (hRes : ∀ frame bit, program.resume (pair (frameCode frame) [bit]) =
      frameCode (controller.resume frame bit))
    (seedFits : ∀ n, n + 2 ≤ lengthBound.eval n)
    (inputs : ∀ x, (program.boot x = [false] ∧ x ∉ language) ∨
      ∃ (frame : Frame) (value : Bool), program.boot x = true :: frameCode frame ∧
        RecordEvaluates controller frame value ∧ (x ∈ language ↔ value = true) ∧
        ∀ time, ((controller.advance^[time] (.running frame [])).code frameCode).length ≤
          lengthBound.eval x.length) :
    language ∈ PSPACE := by
  refine wordLoop_mem_PSPACE language (recordWordRound_mem_FP program hboot haction hindex hresume)
    lengthBound fun x => ?_
  rcases inputs x with ⟨reject, hnot⟩ | ⟨frame, value, entered, hEval, correct, fits⟩
  · let words : ℕ → List Bool
      | 0 => pair [] x
      | _ + 1 => finalWord false
    refine ⟨words, 0, false, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · intro j hj
      have hzero : j = 0 := by omega
      subst j
      exact (recordWordRound_rejectSeed program reject).symm
    · intro j _
      cases j with
      | zero => simpa only [words, pair_length, List.length_nil, Nat.mul_zero, Nat.zero_add,
          Nat.add_comm] using seedFits x.length
      | succ j =>
        change 2 ≤ lengthBound.eval x.length
        exact (Nat.le_add_left 2 x.length).trans (seedFits x.length)
    · intro j hj
      omega
    · simp [hnot]
  · obtain ⟨last, finish, before⟩ := hEval.firstFinish
    let execute (time : ℕ) := controller.advance^[time] (RecordStack.running frame [])
    let words : ℕ → List Bool
      | 0 => pair [] x
      | time + 1 => (execute time).code frameCode
    refine ⟨words, last, value, rfl, ?_, ?_, ?_, ?_, correct⟩
    · intro j _
      cases j with
      | zero => exact (recordWordRound_seed frameCode program entered).symm
      | succ time =>
        change (execute (time + 1)).code frameCode =
          recordWordRound program ((execute time).code frameCode)
        rw [show execute (time + 1) = controller.advance (execute time)
          from Function.iterate_succ_apply' _ _ _]
        exact (recordWordRound_code controller frameCode program hAct hIdx hRes _).symm
    · intro j _
      cases j with
      | zero => simpa only [words, pair_length, List.length_nil, Nat.mul_zero, Nat.zero_add,
          Nat.add_comm] using seedFits x.length
      | succ j => exact fits j
    · intro j hj
      change ∃ tail, (execute j).code frameCode = false :: tail
      cases hs : execute j with
      | finished bit => exact (before j hj bit hs).elim
      | running active parents => exact ⟨_, rfl⟩
    · change (execute last).code frameCode = finalWord value
      rw [show execute last = .finished value from finish]
      rfl

end RelativizedClasses
