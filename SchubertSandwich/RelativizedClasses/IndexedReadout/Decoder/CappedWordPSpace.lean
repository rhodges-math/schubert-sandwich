import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.WordClock

/-! # Correctness and space of total clocked packed execution -/

namespace RelativizedClasses

open Complexity CircuitIteration Function

private theorem clockEvaluation (step : List Bool → List Bool) (bound : Polynomial ℕ)
    (source state : List Bool) (time : ℕ) :
    RecordEvaluates (wordClockController step bound) ⟨source, state, time⟩
      (scanOrbit (cappedWordNext step (bound.eval source.length))
        (fun w => decide (w = finalWord true)) (time + 1) state) := by
  induction time generalizing state with
  | zero =>
    by_cases h : state = finalWord true
    · simp only [scanOrbit, h, decide_true, Bool.true_or]
      exact .answer (by simp [wordClockController])
    · simp only [scanOrbit, decide_eq_false h, Bool.false_or]
      exact .answer (by simp [wordClockController, h])
  | succ time ih =>
    by_cases h : state = finalWord true
    · simp only [scanOrbit, h, decide_true, Bool.true_or]
      exact .answer (by simp [wordClockController])
    · rw [scanOrbit]
      simp only [decide_eq_false h, Bool.false_or]
      exact .next (by simp [wordClockController, h]) (ih _)

private def validClockStack (bound : ℕ) (source : List Bool) : RecordStack WordClockFrame → Prop
  | .finished _ => True
  | .running active saved => saved = [] ∧ active.source = source ∧
      active.state.length ≤ bound ∧ active.time ≤ 2 ^ (bound + 1)

private theorem validClockStack_advance (step : List Bool → List Bool) (bound : Polynomial ℕ)
    {source : List Bool} (hbound : 2 ≤ bound.eval source.length)
    {stack : RecordStack WordClockFrame} (valid : validClockStack (bound.eval source.length)
      source stack) :
    validClockStack (bound.eval source.length) source ((wordClockController step bound).advance
      stack) := by
  cases stack with
  | finished _ => trivial
  | running frame saved =>
    obtain ⟨rfl, hs, hlen, htime⟩ := valid
    by_cases h : frame.state = finalWord true
    · simp [RecordController.advance, wordClockController, h,
        RecordController.returnInto, validClockStack]
    · by_cases hz : frame.time = 0
      · simp [RecordController.advance, wordClockController, h, hz,
          RecordController.returnInto, validClockStack]
      · simp only [RecordController.advance, wordClockController, ite_eq_right h, ite_eq_right hz,
          validClockStack]
        refine ⟨trivial, hs, ?_, (Nat.sub_le _ _).trans htime⟩
        rw [hs]
        exact cappedWordNext_length_le step hbound _

private theorem validClockStack_length {B : ℕ} {source : List Bool}
    {stack : RecordStack WordClockFrame} (valid : validClockStack B source stack) :
    (stack.code WordClockFrame.code).length ≤ 4 * source.length + 6 * B + 16 := by
  cases stack with
  | finished _ => simp [RecordStack.code, finalWord]
  | running frame saved =>
    obtain ⟨rfl, hsrc, hstate, htime⟩ := valid
    have ht := Nat.size_le_size htime
    rw [Nat.size_pow, ← Nat.size_eq_bits_len] at ht
    simp only [RecordStack.code, recordStackBody, pendingRecordWord, WordClockFrame.code,
      List.length_cons, pair_length, List.length_nil, Nat.add_zero, hsrc]
    omega

/-- The capped interpreter accepts when its deterministic iteration visits the accepting word. -/
def CappedWordIteration (step : List Bool → List Bool) (bound : Polynomial ℕ) : Language :=
  {x | ∃ t, (cappedWordNext step (bound.eval x.length))^[t] (pair [] x) = finalWord true}

/-- A bounded packed-state iteration of an FP transition is a total polynomial-space decider.
The explicit clock handles malformed words and cycles. -/
theorem cappedWordIteration_mem_PSPACE {step : List Bool → List Bool} (hs : step ∈ FP)
    (bound : Polynomial ℕ) (hbound : ∀ n, n + 2 ≤ bound.eval n) :
    CappedWordIteration step bound ∈ PSPACE := by
  let controller := wordClockController step bound
  let program := wordClockProgram step bound
  let resource : Polynomial ℕ := 4 * Polynomial.X + 6 * bound + 16
  have heval (n : ℕ) : resource.eval n = 4 * n + 6 * bound.eval n + 16 := by simp [resource]
  refine recordWordRunner_mem_PSPACE controller WordClockFrame.code program
    (CappedWordIteration step bound) resource
    (wordClockProgram_boot_mem_FP step bound) (clockWordAction_mem_FP hs bound)
    (constFn_mem_FP []) pairFst_mem_FP (wordClockProgram_action_code step bound)
    (fun _ => rfl) (fun _ _ => pairFst_pair _ _) (fun n => by rw [heval]; omega) fun x => ?_
  let frame := initialWordClock bound x
  let B := bound.eval x.length
  let count := (2 : ℕ) ^ (B + 1)
  let state := pair [] x
  have hslen : state.length ≤ B := by simpa only [state, pair_length, List.length_nil, Nat.mul_zero,
    Nat.zero_add, Nat.add_comm] using hbound x.length
  have hB : 2 ≤ B := (Nat.le_add_left 2 x.length).trans (hbound x.length)
  let bit := scanOrbit (cappedWordNext step B) (fun w => decide (w = finalWord true))
    (count + 1) state
  refine Or.inr ⟨frame, bit, rfl, clockEvaluation step bound x state count, ?_, ?_⟩
  · change (∃ t, (cappedWordNext step B)^[t] state = finalWord true) ↔ bit = true
    rw [cappedWordNext_firstHit step hB state hslen]
    unfold bit
    rw [scanOrbit_eq_true]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, Nat.lt_succ_of_le ht, hv⟩
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, Nat.le_of_lt_succ ht, hv⟩
  · intro time
    have hvalid : validClockStack B x
        (controller.advance^[time] (RecordStack.running frame [])) := by
      induction time with
      | zero => exact ⟨rfl, rfl, hslen, le_rfl⟩
      | succ time ih =>
        rw [Function.iterate_succ_apply']
        exact validClockStack_advance step bound hB ih
    rw [heval]
    exact validClockStack_length hvalid

end RelativizedClasses
