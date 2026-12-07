import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.WorkTagWorkspace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline

/-! # Consuming the Boolean tags of a parked register frame -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Advance past one bit on the tag tape. All other tapes stay parked. -/
def MachineTapes.consumeTag {n : ℕ} (first : MachineTapes n) (tag : Fin n) : MachineTapes n :=
  first.setWork tag ((first.work tag).move .right)

/-- Moving past the tag preserves parking after the seam. -/
theorem MachineTapes.consumeTag_parked {n : ℕ} {first : MachineTapes n}
    (parked : first.Parked) (tag : Fin n) : (first.consumeTag tag).Parked :=
  first.setWork_parked parked ⟨by
    change 1 ≤ (first.work tag).head + 1
    omega, (parked.2.1 tag).2⟩

/-- Moving past the tag preserves the start markers. -/
theorem MachineTapes.consumeTag_markers {n : ℕ} {first : MachineTapes n}
    (markers : first.Markers) (tag : Fin n) : (first.consumeTag tag).Markers :=
  markers.setWork tag _ ((markers.2.1 tag).move .right)

/-- Moving past the tag stays within register capacity. -/
theorem MachineTapes.consumeTag_fits {n capacity : ℕ} {first : MachineTapes n}
    (fits : first.RegistersFit capacity) {tag : Fin n} (head : (first.work tag).head < capacity) :
    (first.consumeTag tag).RegistersFit capacity :=
  fits.setWork tag _ (by change (first.work tag).head + 1 ≤ capacity; omega) (fits tag).2

/-- Consuming the tag changes only the tag register head. -/
theorem consumeTag_eq {n : ℕ} {first : MachineTapes n} (parked : first.Parked)
    (tag : Fin n) :
    (⟨transitionInput first.input,
      fun i => if i = tag then (first.work i).move .right else transitionTape (first.work i),
      transitionTape first.output⟩ : MachineTapes n) = first.consumeTag tag := by
  refine MachineTapes.ext_work (transitionInput_eq_self parked.1.read_ne_start) ?_
    (transitionTape_eq_self parked.2.2.read_ne_start)
  intro i
  by_cases selected : i = tag
  · subst i
    simp [MachineTapes.consumeTag, MachineTapes.setWork_at]
  · rw [show (first.consumeTag tag).work i = first.work i from
      MachineTapes.setWork_elsewhere _ selected _]
    simp only [selected, ite_false]
    exact transitionTape_eq_self (parked.2.1 i).read_ne_start

/-- A bit-selected operation on parked tapes does not disturb its nondesignated registers. -/
theorem WorkspaceBetween.tag_one_parked {n m space : ℕ} (tag : Fin n) (one zero : TM n)
    (first last : MachineTapes n) (initialParked : first.Parked) (finalParked : last.Parked)
    (markers : first.Markers)
    (fits : (first.atState (workTagTM tag one zero).qstart).WithinDecisionSpace m space)
    (selected : (first.work tag).read = Γ.one)
    (run : WorkspaceBetween one (first.consumeTag tag) last m space) :
    WorkspaceBetween (workTagTM tag one zero) first last m (space + 1) := by
  have h := WorkspaceBetween.tag_one tag one zero first last m space markers.2.1 fits selected
    (by rw [consumeTag_eq initialParked]; exact run)
  rw [last.advanceMarkers_eq finalParked] at h
  exact h

/-- A zero tag selects the other operation at the same parked boundary. -/
theorem WorkspaceBetween.tag_zero_parked {n m space : ℕ} (tag : Fin n) (one zero : TM n)
    (first last : MachineTapes n) (initialParked : first.Parked) (finalParked : last.Parked)
    (markers : first.Markers)
    (fits : (first.atState (workTagTM tag one zero).qstart).WithinDecisionSpace m space)
    (selected : (first.work tag).read ≠ Γ.one)
    (run : WorkspaceBetween zero (first.consumeTag tag) last m space) :
    WorkspaceBetween (workTagTM tag one zero) first last m (space + 1) := by
  have h := WorkspaceBetween.tag_zero tag one zero first last m space markers.2.1 fits selected
    (by rw [consumeTag_eq initialParked]; exact run)
  rw [last.advanceMarkers_eq finalParked] at h
  exact h

end RelativizedClasses
