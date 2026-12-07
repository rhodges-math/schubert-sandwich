import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.WorkTagWorkspace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import Complexitylib.Models.TuringMachine.Tape.Encoding

/-! # Dispatching a finite table of tape programs from a bounded bit tag -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Read a fixed number of tag bits before executing the selected register program. -/
def registerTagTM {k : ℕ} (tag : Fin k) : ℕ → (List Bool → TM k) → TM k
  | 0, branch => branch []
  | length + 1, branch => workTagTM tag
    (registerTagTM tag length (fun rest => branch (true :: rest)))
    (registerTagTM tag length (fun rest => branch (false :: rest)))

/-- Advancing a selector does not change any of its cells or any other tape. -/
def advanceTagFrame {k : ℕ} (frame : MachineTapes k) (tag : Fin k) (length : ℕ) :
    MachineTapes k :=
  frame.setWork tag ⟨(frame.work tag).head + length, (frame.work tag).cells⟩

private theorem advanceTagFrame_zero {k : ℕ} (frame : MachineTapes k) (tag : Fin k) :
    advanceTagFrame frame tag 0 = frame := by
  apply MachineTapes.ext_work
  · rfl
  · intro i
    by_cases hi : i = tag
    · subst i
      rw [advanceTagFrame, MachineTapes.setWork_at]
      exact Tape.ext rfl rfl
    · exact MachineTapes.setWork_elsewhere _ hi _
  · rfl

private theorem advanceTagFrame_next {k : ℕ} (frame : MachineTapes k) (tag : Fin k)
    (length : ℕ) :
    advanceTagFrame (advanceTagFrame frame tag 1) tag length =
      advanceTagFrame frame tag (length + 1) := by
  apply MachineTapes.ext_work
  · rfl
  · intro i
    by_cases hi : i = tag
    · subst i
      simp only [advanceTagFrame, MachineTapes.setWork_at]
      have same : (frame.work tag).head + 1 + length =
          (frame.work tag).head + (length + 1) := by omega
      exact Tape.ext same rfl
    · simp only [advanceTagFrame, MachineTapes.setWork_elsewhere _ hi _]
  · rfl

/-- All program branches may take arbitrary time. Dispatch uses just one head move per tag bit. -/
theorem registerTag_between {k inputLength space : ℕ} (tag : Fin k)
    (branch : List Bool → TM k) (first finish : MachineTapes k)
    (word : List Bool) (parked : first.Parked) (markers : first.Markers)
    (firstFit : (first.atState ()).WithinDecisionSpace inputLength space)
    (tagFit : (first.work tag).head + word.length ≤ space)
    (reading : (first.work tag).HasBinarySuffix word)
    (endParked : finish.Parked)
    (run : WorkspaceBetween (branch word) (advanceTagFrame first tag word.length) finish
      inputLength space) :
    WorkspaceBetween (registerTagTM tag word.length branch) first finish inputLength
      (space + word.length) := by
  induction word generalizing first branch with
  | nil =>
    simpa only [List.length_nil, registerTagTM, Nat.add_zero, advanceTagFrame_zero] using run
  | cons bit tail ih =>
    let mid := advanceTagFrame first tag 1
    let chosen := fun rest => branch (bit :: rest)
    have atTag : mid.work tag = (first.work tag).move .right := by
      rw [show mid.work tag = _ from MachineTapes.setWork_at _ _ _]
      rfl
    have other (i : Fin k) (different : i ≠ tag) : mid.work i = first.work i :=
      MachineTapes.setWork_elsewhere _ different _
    have midParked : mid.Parked :=
      first.setWork_parked parked ⟨by
        change 1 ≤ (first.work tag).head + 1
        omega, parked.2.1 tag |>.2⟩
    have midMarkers : mid.Markers := markers.setWork tag _ (markers.2.1 tag)
    have midFit : (mid.atState ()).WithinDecisionSpace inputLength space := by
      refine ⟨⟨fun i => ?_, firstFit.1.2⟩, firstFit.2⟩
      by_cases same : i = tag
      · subst i
        change (mid.work tag).head ≤ space
        rw [atTag]
        change (first.work tag).head + 1 ≤ space
        simp only [List.length_cons] at tagFit
        omega
      · change (mid.work i).head ≤ space
        rw [other i same]
        exact firstFit.1.1 i
    have cursor : (mid.work tag).HasBinarySuffix tail := by
      rw [atTag]
      exact reading.move_right_cons
    have selectedRun : WorkspaceBetween (chosen tail)
        (advanceTagFrame mid tag tail.length) finish inputLength space := by
      rw [advanceTagFrame_next]
      exact run
    have restRun := ih chosen mid midParked midMarkers midFit (by
      rw [atTag]
      change (first.work tag).head + 1 + tail.length ≤ space
      simp only [List.length_cons] at tagFit
      omega) cursor selectedRun
    let one := registerTagTM tag tail.length (fun remaining => branch (true :: remaining))
    let zero := registerTagTM tag tail.length (fun remaining => branch (false :: remaining))
    have entry : (⟨transitionInput first.input,
        fun i => if i = tag then (first.work i).move .right else transitionTape (first.work i),
        transitionTape first.output⟩ : MachineTapes k) = mid := by
      refine MachineTapes.ext_work (transitionInput_eq_self parked.1.read_ne_start) (fun i => ?_)
        (transitionTape_eq_self parked.2.2.read_ne_start)
      by_cases same : i = tag
      · subst i
        exact (ite_eq_left rfl).trans atTag.symm
      · change (if i = tag then (first.work i).move .right else transitionTape (first.work i)) =
          mid.work i
        rw [ite_eq_right same, other i same]
        exact transitionTape_eq_self (parked.2.1 i).read_ne_start
    have initialFit : (first.atState (workTagTM tag one zero).qstart).WithinDecisionSpace
        inputLength space := firstFit
    have initial := decisionWindow_mono initialFit (show space ≤ space + tail.length by omega)
    have read := reading.read_cons
    have finalFrame : finish.advanceMarkers = finish := finish.advanceMarkers_eq endParked
    cases bit with
    | false =>
      have jumped := WorkspaceBetween.tag_zero tag one zero first finish inputLength
        (space + tail.length) markers.2.1 initial (by rw [read]; decide) (entry.symm ▸ restRun)
      rw [finalFrame] at jumped
      exact jumped.mono (by simp only [List.length_cons]; omega)
    | true =>
      have jumped := WorkspaceBetween.tag_one tag one zero first finish inputLength
        (space + tail.length) markers.2.1 initial (by rw [read]; rfl) (entry.symm ▸ restRun)
      rw [finalFrame] at jumped
      exact jumped.mono (by simp only [List.length_cons]; omega)

end RelativizedClasses
