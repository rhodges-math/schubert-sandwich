import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordFirstFinish
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordPhases

/-! # Each verified record run is bounded along its computed reply sequence -/

namespace RelativizedClasses

open Function

variable {Frame : Type} {controller : RecordController Frame}

/-- Verified local execution preserves the record rank and charges each frame along the run. -/
inductive RecordEvaluatesWithin (code : Frame → List Bool) (width : ℕ) :
    Frame → Bool → Prop
  | answer {frame bit} (fits : (code frame).length ≤ width)
      (step : controller.localAction frame = .answer bit) :
      RecordEvaluatesWithin code width frame bit
  | next {frame after bit} (fits : (code frame).length ≤ width)
      (step : controller.localAction frame = .next after)
      (rank : controller.index after = controller.index frame)
      (rest : RecordEvaluatesWithin code width after bit) :
      RecordEvaluatesWithin code width frame bit
  | request {frame child saved value bit} (fits : (code frame).length ≤ width)
      (fitsSaved : (code saved).length ≤ width)
      (step : controller.localAction frame = .request child saved)
      (earlier : controller.index child < controller.index saved)
      (rank : controller.index saved = controller.index frame)
      (resumeRank : controller.index (controller.resume saved value) = controller.index saved)
      (read : RecordEvaluatesWithin code width child value)
      (rest : RecordEvaluatesWithin code width (controller.resume saved value) bit) :
      RecordEvaluatesWithin code width frame bit

/-- The stack bound retains the exact return semantics. -/
theorem RecordEvaluatesWithin.evaluates {code : Frame → List Bool} {width : ℕ}
    {frame : Frame} {bit : Bool}
    (run : RecordEvaluatesWithin (controller := controller) code width frame bit) :
    RecordEvaluates controller frame bit := by
  induction run with
  | answer _ step => exact .answer step
  | next _ step _ _ ih => exact .next step ih
  | request _ _ step earlier _ _ _ _ hChild hRest => exact .request step earlier hChild hRest

private theorem running_rank_change {rank : ℕ} {frame alternative : Frame} {parents : List Frame}
    (h : controller.index alternative = controller.index frame)
    (ranked : (RecordStack.running frame parents).Ranked controller rank) :
    (RecordStack.running alternative parents).Ranked controller rank := by
  simpa only [RecordStack.Ranked, RecordStack.frames, List.forall_mem_cons, List.map_cons,
    h] using ranked

private theorem running_rank_push {rank : ℕ} {child frame saved : Frame} {parents : List Frame}
    (h : controller.index saved = controller.index frame)
    (earlier : controller.index child < controller.index saved)
    (ranked : (RecordStack.running frame parents).Ranked controller rank) :
    (RecordStack.running child (saved :: parents)).Ranked controller rank := by
  have hr := running_rank_change h ranked
  simp only [RecordStack.Ranked, RecordStack.frames, List.forall_mem_cons, List.map_cons] at hr ⊢
  obtain ⟨⟨ha, hp⟩, horder⟩ := hr
  refine ⟨⟨earlier.trans ha, ha, hp⟩, List.pairwise_cons.mpr ⟨?_, horder⟩⟩
  intro index hindex
  rcases List.mem_cons.mp hindex with hself | hlater
  · simpa only [hself] using earlier
  · exact earlier.trans ((List.pairwise_cons.mp horder).1 _ hlater)

/-- Along a validated execution only the computed bit resumes each caller, with every live frame
charged. -/
theorem RecordEvaluatesWithin.run {code : Frame → List Bool} {width rank : ℕ}
    {frame : Frame} {bit : Bool}
    (run : RecordEvaluatesWithin (controller := controller) code width frame bit)
    (parents : List Frame)
    (ranked : (RecordStack.running frame parents).Ranked controller rank)
    (fitsParents : ∀ f ∈ parents, (code f).length ≤ width) :
    ∃ time, controller.advance^[time] (.running frame parents) = controller.returnInto parents bit ∧
      ∀ i < time, let stack := controller.advance^[i] (.running frame parents)
        stack.Ranked controller rank ∧ ∀ f ∈ stack.frames, (code f).length ≤ width := by
  induction run generalizing parents with
  | answer fits step =>
    refine ⟨1, by rw [iterate_one, RecordController.advance, step], ?_⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact ⟨ranked, by simpa only [iterate_zero_apply, RecordStack.frames, List.forall_mem_cons]
      using (And.intro fits fitsParents)⟩
  | @next frame after bit fits step hRank _ ih =>
    obtain ⟨time, ht, trace⟩ := ih parents (running_rank_change hRank ranked) fitsParents
    have hstep : controller.advance (.running frame parents) = .running after parents := by
      rw [RecordController.advance, step]
    refine ⟨time + 1, by rw [iterate_succ_apply, hstep, ht], ?_⟩
    intro i hi
    cases i with
    | zero =>
      exact ⟨ranked, by simpa only [iterate_zero_apply, RecordStack.frames, List.forall_mem_cons]
        using (And.intro fits fitsParents)⟩
    | succ i =>
      simp only [iterate_succ_apply, hstep]
      exact trace i (by omega)
  | @request frame child saved value bit fits fitsSaved step earlier hRank hResume _ _
    childIH restIH =>
    have hstep : controller.advance (.running frame parents) = .running child (saved ::
      parents) := by
      simp only [RecordController.advance, step, ite_eq_left earlier]
    have hrChild := running_rank_push hRank earlier ranked
    have hrRest := running_rank_change (hResume.trans hRank) ranked
    have fitChild : ∀ f ∈ saved :: parents, (code f).length ≤ width :=
      List.forall_mem_cons.mpr ⟨fitsSaved, fitsParents⟩
    obtain ⟨childTime, childDone, childTrace⟩ := childIH _ hrChild fitChild
    obtain ⟨restTime, restDone, restTrace⟩ := restIH _ hrRest fitsParents
    have childFinish : controller.advance^[childTime] (.running child (saved :: parents)) =
        .running (controller.resume saved value) parents := childDone
    refine ⟨restTime + childTime + 1, ?_, ?_⟩
    · rw [iterate_succ_apply, hstep, iterate_add_apply, childFinish, restDone]
    · intro i hi
      cases i with
      | zero =>
        exact ⟨ranked, by simpa only [iterate_zero_apply, RecordStack.frames, List.forall_mem_cons]
          using (And.intro fits fitsParents)⟩
      | succ i =>
        simp only [iterate_succ_apply, hstep]
        by_cases hchild : i < childTime
        · exact childTrace i hchild
        · have hdiff : i - childTime < restTime := by omega
          rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hchild), iterate_add_apply, childFinish]
          exact restTrace (i - childTime) hdiff

/-- The charge and rank are enough to bound each serialized stack along the exact run. -/
theorem RecordEvaluatesWithin.stack_length {code : Frame → List Bool} {width records phases : ℕ}
    {frame : Frame} {bit : Bool}
    (run : RecordEvaluatesWithin (controller := controller) code width frame bit)
    (hindex : controller.index frame < records * phases) (time : ℕ) :
    ((controller.advance^[time] (.running frame [])).code code).length ≤
      (records + 1) * (phases * (2 * width + 2) + 2) := by
  obtain ⟨last, final, trace⟩ := run.run (rank := records * phases) []
    (by simp [RecordStack.Ranked, RecordStack.frames, hindex]) (by simp)
  by_cases hb : time < last
  · obtain ⟨ranked, sized⟩ := trace time hb
    exact RecordStack.phaseCode_length_le controller code _ records phases width ranked sized
  · change controller.advance^[last] (.running frame []) = .finished bit at final
    have done : controller.advance^[time] (.running frame []) = .finished bit := by
      rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hb), iterate_add_apply, final,
        RecordController.finished_iterate]
    rw [done]
    change 2 ≤ _
    have hn : 1 ≤ records + 1 := Nat.le_add_left _ _
    have hp : 2 ≤ phases * (2 * width + 2) + 2 := Nat.le_add_left _ _
    exact (Nat.mul_le_mul hn hp : 1 * 2 ≤ _)

end RelativizedClasses
