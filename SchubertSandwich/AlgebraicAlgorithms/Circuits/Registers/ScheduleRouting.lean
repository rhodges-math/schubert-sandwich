import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.SchedulePadding
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LayerSubschedule

/-! # Sequential schedules connected by a single routing layer -/

namespace RelativizedClasses

/-- A source bank with all input bits already in its result prefix. -/
abbrev bitSource (width : ℕ) : LayerSchedule where
  width := width
  depth := 0
  literalCount := width
  resultCount := width
  literalCount_le := le_rfl
  resultCount_le := le_rfl
  gate _ _ := .constant false

/-- A source bank reads its input bits directly. -/
theorem bitSource_contents {width : ℕ} (input : Fin width → Bool) (i : Fin width) :
    (bitSource width).contents input 0 i.val = input i := by
  change (if h : i.val < width then input ⟨i.val, h⟩ else false) = _
  rw [dite_eq_left i.isLt]

/-- Run one schedule, route its terminal register values, and run the next
schedule. Both schedules use the same padded register array. -/
abbrev LayerSchedule.routeInto (s t : LayerSchedule) (route : ℕ → AddressedGate) : LayerSchedule :=
  let W := max s.width t.width
  let S := s.zeroExtend W (le_max_left _ _)
  let T := t.zeroExtend W (le_max_right _ _)
  S.append (1 + t.depth) t.resultCount T.resultCount_le fun step wire =>
    if step = 0 then
      if wire < t.literalCount then route wire else .constant false
    else T.gate (step - 1) wire

/-- The routed successor receives exactly the indicated bits from the final
register array of the predecessor. -/
theorem LayerSchedule.routeInto_contents (s t : LayerSchedule) (route : ℕ → AddressedGate)
    (input : Fin s.literalCount → Bool) :
    let next := fun i : Fin t.literalCount => (route i.val).eval (s.contents input s.depth)
    (s.routeInto t route).contents input (s.routeInto t route).depth = t.contents next t.depth := by
  let W := max s.width t.width
  let S := s.zeroExtend W (le_max_left _ _)
  let T := t.zeroExtend W (le_max_right _ _)
  let U := s.routeInto t route
  let next := fun i : Fin t.literalCount => (route i.val).eval (s.contents input s.depth)
  let start := s.depth + 1
  let tail := fun step wire => if step = 0 then
    if wire < t.literalCount then route wire else .constant false
    else T.gate (step - 1) wire
  have hinit : U.contents input s.depth = s.contents input s.depth := by
    exact (S.contents_append_initial (1 + t.depth) t.resultCount T.resultCount_le tail input
      S.depth le_rfl).trans (s.contents_zeroExtend W (le_max_left _ _) input s.depth)
  have hpack : U.contents input start = T.contents next 0 := by
    funext wire
    by_cases hw : wire < W
    · have hnext := S.contents_append_next (1 + t.depth) t.resultCount T.resultCount_le
        (fun step wire => if step = 0 then
          if wire < t.literalCount then route wire else .constant false
          else T.gate (step - 1) wire)
        input (step := 0) (by omega) hw
      simp only [Nat.add_zero, ite_true] at hnext
      change U.contents input start wire =
        (if wire < t.literalCount then route wire else .constant false).eval
          (U.contents input s.depth) at hnext
      rw [hnext, hinit, LayerSchedule.contents]
      by_cases h : wire < t.literalCount
      · rw [ite_eq_left h, dite_eq_left h]
      · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
    · exact (contents_zero_outside U input start wire hw).trans
        (contents_zero_outside T next 0 wire hw).symm
  have hdepth : start + T.depth = U.depth := by
    change s.depth + 1 + t.depth = s.depth + (1 + t.depth)
    omega
  have hgate (j : ℕ) (_hj : j < T.depth) (wire : ℕ) :
      U.gate (start + j) wire = T.gate j wire := by
    change (if start + j < s.depth then _ else
      if start + j - s.depth = 0 then _ else T.gate (start + j - s.depth - 1) wire) = _
    have h₁ : ¬ start + j < s.depth := by dsimp [start]; omega
    have h₂ : start + j - s.depth = 1 + j := by dsimp [start]; omega
    rw [ite_eq_right h₁, h₂, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [← hdepth, U.contents_subschedule T input next start rfl hdepth.le hgate hpack T.depth le_rfl]
  exact t.contents_zeroExtend W (le_max_right _ _) next t.depth

end RelativizedClasses
