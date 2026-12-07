import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LayerTail
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LayerSubschedule
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelBlocks

/-! # Repeated routed circuits in a fixed register frame -/

namespace RelativizedClasses

/-- The first layer of each round routes the next operation's literals. -/
def repeatedScheduleGate (s : LayerSchedule) (route : ℕ → ℕ → AddressedGate) (step wire : ℕ) :
    AddressedGate :=
  let period := s.depth + 1
  let offset := step % period
  if offset = 0 then
    if wire < s.literalCount then route (step / period) wire else .constant false
  else s.gate (offset - 1) wire

/-- After the initial schedule, run a fixed number of rounds in the same width. -/
abbrev repeatedSchedule (seed s : LayerSchedule) (rounds : ℕ) (hwidth : seed.width = s.width)
    (route : ℕ → ℕ → AddressedGate) : LayerSchedule :=
  seed.append (rounds * (s.depth + 1)) s.resultCount
    (by rw [hwidth]; exact s.resultCount_le) (repeatedScheduleGate s route)

/-- The layer carrying the complete state after a given number of rounds. -/
def repeatedScheduleBoundary (seed s : LayerSchedule) (r : ℕ) : ℕ :=
  seed.depth + r * (s.depth + 1)

/-- Each round executes the inner schedule on the current routed state. -/
theorem repeatedSchedule_next {seed s : LayerSchedule} {rounds r : ℕ} (hr : r < rounds)
    (hwidth : seed.width = s.width) (route : ℕ → ℕ → AddressedGate)
    (input : Fin seed.literalCount → Bool) :
    let S := repeatedSchedule seed s rounds hwidth route
    let prior := S.contents input (repeatedScheduleBoundary seed s r)
    let next := fun i : Fin s.literalCount => (route r i.val).eval prior
    S.contents input (repeatedScheduleBoundary seed s (r + 1)) = s.contents next s.depth := by
  let S := repeatedSchedule seed s rounds hwidth route
  let period := s.depth + 1
  let cut := repeatedScheduleBoundary seed s r
  let start := cut + 1
  let args := fun i : Fin s.literalCount => (route r i.val).eval (S.contents input cut)
  change S.contents input (repeatedScheduleBoundary seed s (r + 1)) = s.contents args s.depth
  have hp : 0 < period := Nat.zero_lt_succ _
  have hround : r * period < rounds * period := Nat.mul_lt_mul_of_pos_right hr hp
  have hnext : start + s.depth = repeatedScheduleBoundary seed s (r + 1) := by
    change seed.depth + r * period + 1 + s.depth = seed.depth + (r + 1) * period
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [period]
    omega
  have hdepth : start + s.depth ≤ S.depth := by
    rw [hnext]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)) _
  have hargs : S.contents input start = s.contents args 0 := by
    funext wire
    by_cases hwire : wire < s.width
    · have hw : wire < seed.width := by rwa [hwidth]
      have hh := seed.contents_append_next (rounds * period) s.resultCount S.resultCount_le
        (repeatedScheduleGate s route) input hround hw
      change S.contents input start wire =
        (repeatedScheduleGate s route (r * period) wire).eval (S.contents input cut) at hh
      rw [hh]
      simp only [repeatedScheduleGate, ← show period = s.depth + 1 from rfl, Nat.mul_mod_left,
        ite_true, Nat.mul_div_cancel _ hp, LayerSchedule.contents]
      by_cases h : wire < s.literalCount
      · rw [ite_eq_left h, dite_eq_left h]
      · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
    · exact (contents_zero_outside S input start wire (by rwa [show S.width = s.width from
      hwidth])).trans
        (contents_zero_outside s args 0 wire hwire).symm
  have hg (step : ℕ) (hs : step < s.depth) (wire : ℕ) :
      S.gate (start + step) wire = s.gate step wire := by
    have he : start + step = seed.depth + (r * period + (1 + step)) := by
      change seed.depth + r * period + 1 + step = _
      omega
    have hsub : 1 + step < period := by dsimp only [period]; omega
    rw [he]
    change (if seed.depth + (r * period + (1 + step)) < seed.depth then _
      else repeatedScheduleGate s route (seed.depth + (r * period + (1 + step)) - seed.depth)
        wire) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    change (if (r * period + (1 + step)) % period = 0 then _
      else s.gate ((r * period + (1 + step)) % period - 1) wire) = _
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsub, ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  rw [← hnext, S.contents_subschedule s input args start hwidth hdepth hg hargs s.depth le_rfl]

end RelativizedClasses
