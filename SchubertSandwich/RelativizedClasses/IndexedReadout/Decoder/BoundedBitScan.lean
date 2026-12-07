import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedRecordEvaluation

/-! # Bounded scans over binary cursors reuse the same local continuation proof -/

namespace RelativizedClasses

/-- A left-to-right scan returns to one caller after the first true child or the exhausted
suffix. -/
theorem RecordEvaluatesWithin.scanFirstTrue {Frame : Type} (controller : RecordController Frame)
    (code : Frame → List Bool) {count width rank : ℕ}
    (bits : Fin count → Bool) (frame : ℕ → Frame) (child : Fin count → Frame)
    (answer : Bool)
    (fits : ∀ i ≤ count, (code (frame i)).length ≤ width)
    (rankFrame : ∀ i, controller.index (frame i) = rank)
    (ask : ∀ i : Fin count, controller.localAction (frame i.val) = .request (child i) (frame i.val))
    (read : ∀ i : Fin count, controller.index (child i) < rank ∧
      RecordEvaluatesWithin (controller := controller) code width (child i) (bits i))
    (resumeFalse : ∀ i : Fin count, controller.resume (frame i.val) false = frame (i.val + 1))
    (resumeTrueRank : ∀ i : Fin count, controller.index (controller.resume (frame i.val) true)
      = rank)
    (found : ∀ i : Fin count, bits i = true →
      RecordEvaluatesWithin (controller := controller) code width (controller.resume (frame
        i.val) true) answer)
    (exhausted : (∀ i : Fin count, bits i = false) →
      RecordEvaluatesWithin (controller := controller) code width (frame count) answer) :
    RecordEvaluatesWithin (controller := controller) code width (frame 0) answer := by
  have run (fuel : ℕ) : ∀ cursor ≤ count, count - cursor = fuel →
      (∀ i : Fin count, i.val < cursor → bits i = false) →
      RecordEvaluatesWithin (controller := controller) code width (frame cursor) answer := by
    induction fuel with
    | zero =>
      intro cursor hc hf earlier
      have he : cursor = count := by omega
      subst cursor
      exact exhausted (fun i => earlier i i.isLt)
    | succ fuel ih =>
      intro cursor hc hf earlier
      have hi : cursor < count := by omega
      let i : Fin count := ⟨cursor, hi⟩
      have hfit := fits cursor hc
      have hrank : controller.index (controller.resume (frame cursor) (bits i)) =
          controller.index (frame cursor) := by
        cases h : bits i
        · rw [show cursor = i.val from rfl, resumeFalse, rankFrame, rankFrame]
        · rw [show cursor = i.val from rfl, resumeTrueRank, rankFrame]
      refine RecordEvaluatesWithin.request (code := code) (frame := frame cursor) (saved :=
        frame cursor)
        (child := child i) hfit hfit (ask i) (by rw [rankFrame]; exact (read i).1) rfl hrank
          (read i).2 ?_
      cases h : bits i
      · rw [show cursor = i.val from rfl, resumeFalse]
        apply ih (cursor + 1) (by omega) (by omega)
        intro j hj
        by_cases hsame : j.val = cursor
        · have same : j = i := Fin.ext hsame
          rwa [same]
        · exact earlier j (by omega)
      · exact found i h
  exact run count 0 (Nat.zero_le _) (Nat.sub_zero _) (fun i hi => (Nat.not_lt_zero _ hi).elim)

end RelativizedClasses
