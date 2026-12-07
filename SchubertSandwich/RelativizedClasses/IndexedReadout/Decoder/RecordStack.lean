import SchubertSandwich.RelativizedClasses.CircuitIteration.LoopSpace

/-! # Deterministic execution of a stack of earlier indexed requests -/

namespace RelativizedClasses

open Complexity Function

/-- A local transition finishes, continues, or saves the caller before requesting another bit. -/
inductive RecordAction (Frame : Type)
  | answer (value : Bool)
  | next (frame : Frame)
  | request (child saved : Frame)

/-- An indexed machine resumes a saved frame with the requested bit. -/
structure RecordController (Frame : Type) where
  /-- One step of the active record. -/
  localAction : Frame → RecordAction Frame
  /-- Restore the suspended continuation after a child returns. -/
  resume : Frame → Bool → Frame
  /-- The index of each record in the deterministic schedule. -/
  index : Frame → ℕ

/-- A fully evaluated result or the active frame followed by suspended callers. -/
inductive RecordStack (Frame : Type)
  | finished (value : Bool)
  | running (active : Frame) (saved : List Frame)

variable {Frame : Type} (controller : RecordController Frame)

/-- Return into the next caller, or halt with the final bit if the stack is empty. -/
def RecordController.returnInto (parents : List Frame) (value : Bool) : RecordStack Frame :=
  match parents with
  | [] => .finished value
  | parent :: rest => .running (controller.resume parent value) rest

/-- Execute one local transition. An inadmissible child index is rejected immediately. -/
def RecordController.advance : RecordStack Frame → RecordStack Frame
  | .finished value => .finished value
  | .running active parents =>
      match controller.localAction active with
      | .answer value => controller.returnInto parents value
      | .next frame => .running frame parents
      | .request child saved =>
          if controller.index child < controller.index saved then
            .running child (saved :: parents)
          else .finished false

/-- A local evaluation records the child result and the corresponding resumed computation. -/
inductive RecordEvaluates (controller : RecordController Frame) : Frame → Bool → Prop
  | answer {frame value} (h : controller.localAction frame = .answer value) :
      RecordEvaluates controller frame value
  | next {frame after value} (h : controller.localAction frame = .next after)
      (result : RecordEvaluates controller after value) :
      RecordEvaluates controller frame value
  | request {frame child saved bit value} (h : controller.localAction frame = .request child saved)
      (earlier : controller.index child < controller.index saved)
      (childResult : RecordEvaluates controller child bit)
      (result : RecordEvaluates controller (controller.resume saved bit) value) :
      RecordEvaluates controller frame value

/-- A complete local evaluation returns to the exact caller, with all older callers retained. -/
theorem RecordEvaluates.run {controller : RecordController Frame} {frame : Frame} {value : Bool}
    (result : RecordEvaluates controller frame value) (parents : List Frame) :
    ∃ time, controller.advance^[time] (.running frame parents) =
      controller.returnInto parents value := by
  induction result generalizing parents with
  | answer h =>
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, RecordController.advance, h]
  | next h _ ih =>
    obtain ⟨time, run⟩ := ih parents
    refine ⟨time + 1, ?_⟩
    rw [Function.iterate_succ_apply, RecordController.advance, h]
    exact run
  | @request before child saved bit answer h earlier _ _ childIH parentIH =>
    obtain ⟨childTime, childRun⟩ := childIH (saved :: parents)
    obtain ⟨parentTime, parentRun⟩ := parentIH parents
    refine ⟨parentTime + childTime + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    simp only [RecordController.advance, h, ite_eq_left earlier]
    rw [Function.iterate_add_apply, childRun]
    exact parentRun

/-- The active record and suspended callers, ordered from newest to oldest. -/
def RecordStack.frames : RecordStack Frame → List Frame
  | .finished _ => []
  | .running active parents => active :: parents

/-- Steps and resumptions preserve the index of the frame they update. -/
def RecordController.PreservesIndex : Prop :=
  (∀ before after, controller.localAction before = .next after →
    controller.index after = controller.index before) ∧
  (∀ before child saved, controller.localAction before = .request child saved →
    controller.index saved = controller.index before) ∧
  ∀ before value, controller.index (controller.resume before value) = controller.index before

/-- Every frame index lies in the schedule, and calls are strictly toward smaller indices. -/
def RecordStack.Ranked (records : ℕ) (stack : RecordStack Frame) : Prop :=
  (∀ f ∈ stack.frames, controller.index f < records) ∧
    (stack.frames.map controller.index).Pairwise (· < ·)

private theorem RecordController.returnInto_ranked {records : ℕ} {parents : List Frame}
    {value : Bool}
    (h : controller.PreservesIndex)
    (bound : ∀ f ∈ parents, controller.index f < records)
    (order : (parents.map controller.index).Pairwise (· < ·)) :
    (controller.returnInto parents value).Ranked controller records := by
  cases parents with
  | nil => simp [RecordController.returnInto, RecordStack.Ranked, RecordStack.frames]
  | cons parent rest =>
    simp only [RecordController.returnInto, RecordStack.Ranked, RecordStack.frames, List.map_cons,
      h.2.2] at order ⊢
    refine ⟨?_, order⟩
    intro f hmem
    rcases List.mem_cons.mp hmem with rfl | hf
    · rw [h.2.2]
      exact bound _ List.mem_cons_self
    · exact bound _ (List.mem_cons_of_mem _ hf)

/-- A stack of bounded strictly increasing indices holds at most one frame per record. -/
theorem RecordStack.frames_length_le {records : ℕ} {stack : RecordStack Frame}
    (h : stack.Ranked controller records) : stack.frames.length ≤ records := by
  let indices := stack.frames.map controller.index
  have hd : indices.Nodup := h.2.imp fun hlt => ne_of_lt hlt
  have hsubset : indices.toFinset ⊆ Finset.range records := by
    intro i hi
    obtain ⟨f, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (h.1 f hmem)
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hd, Finset.card_range] at hcard
  simpa only [indices, List.length_map] using hcard

end RelativizedClasses
