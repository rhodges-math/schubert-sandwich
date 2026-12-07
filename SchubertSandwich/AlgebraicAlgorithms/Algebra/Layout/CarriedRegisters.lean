import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Keep side registers while computing in a leading register bank -/

namespace RelativizedClasses

/-- The additional registers are copied through every layer of the core schedule. -/
abbrev LayerSchedule.carryAlong (s : LayerSchedule) (extra : ℕ) : LayerSchedule where
  width := s.width + extra
  depth := s.depth
  literalCount := s.width + extra
  resultCount := s.width + extra
  literalCount_le := le_rfl
  resultCount_le := le_rfl
  gate step wire := if wire < s.width then ((s.gate step wire).restrict s.width).atOffset 0
    else .copy wire

/-- Place the core literals in the original prefix and the retained bits after
the original register array. -/
def LayerSchedule.carryInputs (s : LayerSchedule) {extra : ℕ}
    (input : Fin s.literalCount → Bool) (retained : Fin extra → Bool)
    (wire : Fin (s.width + extra)) : Bool :=
  if h : wire.val < s.width then s.contents input 0 wire.val
  else retained ⟨wire.val - s.width, by omega⟩

/-- The extra registers leave the core computation unchanged. -/
theorem LayerSchedule.carryAlong_core (s : LayerSchedule) {extra step wire : ℕ}
    (input : Fin s.literalCount → Bool) (retained : Fin extra → Bool) (hw : wire < s.width) :
    (s.carryAlong extra).contents (s.carryInputs input retained) step wire =
      s.contents input step wire := by
  induction step generalizing wire with
  | zero =>
    have hw' : wire < s.width + extra := hw.trans_le (Nat.le_add_right _ _)
    simp only [contents, carryAlong, dite_eq_left hw', LayerSchedule.carryInputs, dite_eq_left hw]
  | succ step ih =>
    by_cases hs : step < s.depth
    · have hw' : wire < s.width + extra := hw.trans_le (Nat.le_add_right _ _)
      simp only [contents, carryAlong, hs, hw, hw', and_self, ite_true,
        ParallelBitGate.eval_atOffset, zero_add, AddressedGate.eval_restrict]
      congr 1
      funext k
      by_cases h : k < s.width
      · rw [dite_eq_left h]
        exact ih h
      · rw [dite_eq_right h, contents_zero_outside s input step k h]
    · simp [contents, hs]

/-- A retained bit keeps its initial value through the final layer. -/
theorem LayerSchedule.carryAlong_retained (s : LayerSchedule) {extra step : ℕ}
    (input : Fin s.literalCount → Bool) (retained : Fin extra → Bool)
    (hstep : step ≤ s.depth) (k : Fin extra) :
    (s.carryAlong extra).contents (s.carryInputs input retained) step (s.width + k.val)
      = retained k := by
  have hi : s.width + k.val < s.width + extra := Nat.add_lt_add_left k.isLt _
  have hwidth : ¬ s.width + k.val < s.width := by omega
  induction step with
  | zero =>
    simp only [contents, carryAlong, dite_eq_left hi, LayerSchedule.carryInputs,
      dite_eq_right hwidth,
      Nat.add_sub_cancel_left]
  | succ step ih =>
    have hs := Nat.lt_of_succ_le hstep
    simp only [contents, carryAlong, hs, hi, and_self, ite_true, hwidth, ite_false,
      AddressedGate.eval]
    exact ih hs.le

/-- A routing layer loads a core schedule and retained side bits. -/
def LayerSchedule.carryRoute (s : LayerSchedule) (core retained : ℕ → AddressedGate) (wire : ℕ) :
    AddressedGate :=
  if wire < s.width then
    if wire < s.literalCount then core wire else .constant false
  else retained (wire - s.width)

/-- Packing a routed frame agrees with the ordinary core and retained inputs. -/
theorem LayerSchedule.carryRoute_eval (s : LayerSchedule) {extra : ℕ}
    (core hold : ℕ → AddressedGate) (read : ℕ → Bool) (wire : Fin (s.width + extra)) :
    (s.carryRoute core hold wire.val).eval read =
      s.carryInputs (fun i => (core i.val).eval read) (fun i => (hold i.val).eval read) wire := by
  by_cases h : wire.val < s.width
  · simp only [carryRoute, LayerSchedule.carryInputs, ite_eq_left h, dite_eq_left h, contents]
    by_cases hi : wire.val < s.literalCount
    · rw [ite_eq_left hi, dite_eq_left hi]
    · rw [ite_eq_right hi, dite_eq_right hi, AddressedGate.eval]
  · simp only [carryRoute, LayerSchedule.carryInputs, ite_eq_right h, dite_eq_right h]

/-- The core and retained outputs of a routed frame can be read independently. -/
theorem LayerSchedule.routeCarryAlong_contents (s t : LayerSchedule) (extra : ℕ)
    (core hold : ℕ → AddressedGate) (input : Fin s.literalCount → Bool) :
    (s.routeInto (t.carryAlong extra) (t.carryRoute core hold)).contents input
        (s.routeInto (t.carryAlong extra) (t.carryRoute core hold)).depth =
      (t.carryAlong extra).contents
        (t.carryInputs
          (fun i => (core i.val).eval (s.contents input s.depth))
          (fun i => (hold i.val).eval (s.contents input s.depth))) t.depth := by
  rw [LayerSchedule.routeInto_contents]
  congr 1
  funext wire
  exact t.carryRoute_eval core hold (s.contents input s.depth) wire

end RelativizedClasses
