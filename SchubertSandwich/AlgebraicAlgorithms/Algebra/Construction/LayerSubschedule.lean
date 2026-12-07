import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.LayerSchedule

/-! # Execution of a contiguous portion of a register schedule -/

namespace RelativizedClasses

/-- A block of layers with the same gates and initial contents evolves like the
corresponding standalone schedule. -/
theorem LayerSchedule.contents_subschedule (s t : LayerSchedule)
    (input : Fin s.literalCount → Bool) (tailInput : Fin t.literalCount → Bool) (start : ℕ)
    (hwidth : s.width = t.width) (hdepth : start + t.depth ≤ s.depth)
    (hgates : ∀ step < t.depth, ∀ wire, s.gate (start + step) wire = t.gate step wire)
    (hinitial : s.contents input start = t.contents tailInput 0) (step : ℕ) (hstep : step
      ≤ t.depth) :
    s.contents input (start + step) = t.contents tailInput step := by
  induction step with
  | zero => simpa only [Nat.add_zero] using hinitial
  | succ step ih =>
    have ht : step < t.depth := Nat.lt_of_succ_le hstep
    have hs : start + step < s.depth := (Nat.add_lt_add_left ht start).trans_le hdepth
    have hi := ih ht.le
    funext wire
    rw [Nat.add_succ, contents, contents, hwidth]
    simp only [hs, ht, true_and, hgates step ht, hi]

end RelativizedClasses
