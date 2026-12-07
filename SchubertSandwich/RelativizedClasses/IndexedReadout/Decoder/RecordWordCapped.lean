import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.CappedWordPSpace

/-! # The total capped machine preserves every checked earlier-record evaluation -/

namespace RelativizedClasses

open Complexity CircuitIteration Function

variable {Frame : Type} (controller : RecordController Frame) (frameCode : Frame → List Bool)
  (program : RecordWordProgram)

/-- On a bounded run, the size cap and finite-state clock preserve the exact result. -/
theorem recordWordCapped_correct (bound : Polynomial ℕ) {x : List Bool} {frame : Frame}
    {value : Bool}
    (boot : program.boot x = true :: frameCode frame)
    (hAct : ∀ frame, program.action (frameCode frame) = (controller.localAction frame).code
      frameCode)
    (hIdx : ∀ frame, Nat.fromBitsLE (program.index (frameCode frame)) = controller.index frame)
    (hRes : ∀ frame bit, program.resume (pair (frameCode frame) [bit]) =
      frameCode (controller.resume frame bit))
    (evaluation : RecordEvaluates controller frame value)
    (fits : ∀ time, ((controller.advance^[time] (.running frame [])).code frameCode).length ≤
      bound.eval x.length) :
    x ∈ CappedWordIteration (recordWordRound program) bound ↔ value = true := by
  let packed := cappedWordNext (recordWordRound program) (bound.eval x.length)
  let start := RecordStack.running frame []
  have hpacked (time : ℕ) : packed^[time + 1] (pair [] x) =
      (controller.advance^[time] start).code frameCode := by
    induction time with
    | zero =>
      rw [Function.iterate_one]
      unfold packed cappedWordNext
      rw [recordWordRound_seed frameCode program boot]
      exact ite_eq_left (fits 0)
    | succ time ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      unfold packed cappedWordNext
      rw [recordWordRound_code controller frameCode program hAct hIdx hRes]
      have h := fits (time + 1)
      rw [Function.iterate_succ_apply'] at h
      exact ite_eq_left h
  obtain ⟨last, hfinish, earlier⟩ := evaluation.firstFinish
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero => change false :: true :: x = [true, true] at ht; cases ht
    | succ time =>
      change packed^[time + 1] (pair [] x) = finalWord true at ht
      rw [hpacked] at ht
      have hterm : controller.advance^[time] start = .finished true := by
        cases h : controller.advance^[time] start with
        | finished bit =>
          rw [h] at ht
          cases bit
          · simp [RecordStack.code, finalWord] at ht
          · rfl
        | running _ _ =>
          rw [h] at ht
          change false :: _ = true :: _ at ht
          cases ht
      have hle : last ≤ time := by
        by_contra! hn
        exact earlier time hn true hterm
      change controller.advance^[last] start = .finished value at hfinish
      have hstable : controller.advance^[time] start = .finished value := by
        rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hfinish,
          RecordController.finished_iterate]
      exact RecordStack.finished.inj (hstable.symm.trans hterm)
  · intro h
    subst value
    refine ⟨last + 1, ?_⟩
    change packed^[last + 1] (pair [] x) = finalWord true
    rw [hpacked, hfinish]
    rfl

end RelativizedClasses
