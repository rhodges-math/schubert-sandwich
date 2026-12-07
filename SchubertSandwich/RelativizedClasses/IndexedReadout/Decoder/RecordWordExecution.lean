import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordRound

/-! # Exact readback and length of packed recursive record states -/

namespace RelativizedClasses

open Complexity CircuitIteration

variable {Frame : Type} (controller : RecordController Frame) (frameCode : Frame → List Bool)
  (program : RecordWordProgram)

/-- A valid boot packet initializes one live frame. -/
theorem recordWordRound_seed {x : List Bool} {frame : Frame}
    (hboot : program.boot x = true :: frameCode frame) :
    recordWordRound program (pair [] x) = (RecordStack.running frame []).code frameCode := by
  change recordWordRound program (false :: true :: x) = _
  simp [recordWordRound, hboot, RecordStack.code, recordStackBody]

/-- Invalid inputs get the rejecting answer without entering a record. -/
theorem recordWordRound_rejectSeed {x : List Bool} (hboot : program.boot x = [false]) :
    recordWordRound program (pair [] x) = finalWord false := by
  change recordWordRound program (false :: true :: x) = _
  simp [recordWordRound, hboot]

private theorem recordStackBody_ne_nil (head : Frame) (tail : List Frame) :
    recordStackBody frameCode (head :: tail) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [recordStackBody, pair_length, List.length_nil] at hlen
  omega

/-- A packed update agrees with the abstract transition, including the smaller-index guard. -/
theorem recordWordRound_code
    (haction : ∀ frame, program.action (frameCode frame) =
      (controller.localAction frame).code frameCode)
    (hindex : ∀ frame, Nat.fromBitsLE (program.index (frameCode frame)) = controller.index frame)
    (hresume : ∀ frame bit, program.resume (pair (frameCode frame) [bit]) =
      frameCode (controller.resume frame bit))
    (stack : RecordStack Frame) :
    recordWordRound program (stack.code frameCode) =
      (controller.advance stack).code frameCode := by
  cases stack with
  | finished value => rfl
  | running active parents =>
    cases he : controller.localAction active with
    | answer value =>
      cases parents with
      | nil =>
        simp [recordWordRound, dispatchRecordWord, RecordStack.code, recordStackBody,
          pendingRecordWord, RecordController.advance, RecordController.returnInto, haction, he,
          RecordAction.code]
      | cons parent tail =>
        have h := recordStackBody_ne_nil frameCode parent tail
        simp only [recordWordRound, RecordStack.code, recordStackBody, pendingRecordWord,
          List.getElem?_cons_zero, Option.getD_some, Bool.false_eq_true, ite_false,
            List.drop_succ_cons,
          List.drop_zero, pairFst_pair, pairSnd_pair, haction, he, dispatchRecordWord,
            RecordAction.code,
          List.getElem?_cons_succ, RecordController.advance, RecordController.returnInto]
        have hn : pair (frameCode parent) (recordStackBody frameCode tail) ≠ [] := h
        rw [ite_eq_right hn, hresume parent value]
    | next frame =>
      simp [recordWordRound, dispatchRecordWord, RecordStack.code, recordStackBody,
        pendingRecordWord, RecordController.advance, haction, he, RecordAction.code]
    | request child saved =>
      by_cases hlt : controller.index child < controller.index saved <;>
        simp [recordWordRound, dispatchRecordWord, RecordStack.code, recordStackBody,
          pendingRecordWord, RecordController.advance, haction, he, RecordAction.code,
          hindex, hlt]

/-- Each frame contributes twice its content length and two delimiter symbols. -/
theorem recordStackBody_length_le (frames : List Frame) (width : ℕ)
    (hcode : ∀ f ∈ frames, (frameCode f).length ≤ width) :
    (recordStackBody frameCode frames).length ≤ (2 * width + 2) * frames.length := by
  induction frames with
  | nil => rfl
  | cons f frames ih =>
    have hhead := hcode f List.mem_cons_self
    have htail := ih (fun g hg => hcode g (List.mem_cons_of_mem _ hg))
    simp only [recordStackBody, pair_length, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- The workspace for live packed words is linear in the number of permitted records. -/
theorem RecordStack.code_length_le {stack : RecordStack Frame} {records width : ℕ}
    (rank : stack.Ranked controller records) (hcode : ∀ f ∈ stack.frames,
      (frameCode f).length ≤ width) :
    (stack.code frameCode).length ≤ (2 * width + 2) * records + 2 := by
  cases stack with
  | finished _ => simp [RecordStack.code, finalWord]
  | running active saved =>
    have h := recordStackBody_length_le frameCode (active :: saved) width hcode
    have hframes := RecordStack.frames_length_le controller rank
    simpa only [RecordStack.code, pendingRecordWord, List.length_cons, RecordStack.frames,
      Nat.add_assoc] using (Nat.add_le_add_right
        (h.trans (Nat.mul_le_mul_left _ hframes)) 2)

end RelativizedClasses
