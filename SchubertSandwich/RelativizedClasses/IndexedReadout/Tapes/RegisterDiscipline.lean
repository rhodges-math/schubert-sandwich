import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.ParkedRegisterOps
import Complexitylib.Classes.P.Cobham.Internal.Iterate

/-! # Bounding the cells that must be cleared between callbacks -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Every writable register has its head and nonblank cells within the reset capacity. -/
def MachineTapes.RegistersFit {k : ℕ} (tapes : MachineTapes k) (capacity : ℕ) : Prop :=
  ∀ i, (tapes.work i).head ≤ capacity ∧
    ∀ j, capacity < j → (tapes.work i).cells j = Γ.blank

/-- The stationary markers identify the writable tape boundaries. -/
def MachineTapes.Markers {k : ℕ} (tapes : MachineTapes k) : Prop :=
  tapes.input.StartInvariant ∧ (∀ i, (tapes.work i).StartInvariant) ∧ tapes.output.StartInvariant

/-- Assigning a control state preserves the tape markers. -/
theorem MachineTapes.Markers.cfg {k : ℕ} {tapes : MachineTapes k} {Q : Type} (state : Q)
    (markers : tapes.Markers) : CfgStartInvariant (tapes.atState state) := markers

/-- Register and input head bounds give a decision-space bound. -/
theorem MachineTapes.within {k : ℕ} {tapes : MachineTapes k} {Q : Type} (state : Q)
    {inputLength cap : ℕ} (fits : tapes.RegistersFit cap)
    (input : tapes.input.head ≤ inputLength + 1)
    (output : tapes.output.head = 1) :
    (tapes.atState state).WithinDecisionSpace inputLength cap := by
  refine ⟨⟨fun i => (fits i).1, ?_⟩, ?_⟩
  · change tapes.input.head ≤ inputLength + cap + 1
    omega
  · change tapes.output.head ≤ cap + 1
    omega

/-- All cells strictly after the encoded word are blank. -/
theorem registerWord_blank_after {word : List Bool} (j : ℕ) (beyond : word.length < j) :
    (registerWord word).cells j = Γ.blank := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact Tape.init_ofBool_cells_ge _ _ (by omega)

/-- A fitting replacement register preserves the workspace bound. -/
theorem MachineTapes.RegistersFit.setWork {k cap : ℕ} {tapes : MachineTapes k}
    (fit : tapes.RegistersFit cap) (i : Fin k) (tape : Tape)
    (head : tape.head ≤ cap) (blank : ∀ j, cap < j → tape.cells j = Γ.blank) :
    (tapes.setWork i tape).RegistersFit cap := by
  intro j
  change (Function.update tapes.work i tape j).head ≤ cap ∧
    ∀ p, cap < p → (Function.update tapes.work i tape j).cells p = Γ.blank
  by_cases equal : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨head, blank⟩
  · rw [Function.update_of_ne equal]
    exact fit j

/-- A replacement with a start marker preserves all tape markers. -/
theorem MachineTapes.Markers.setWork {k : ℕ} {tapes : MachineTapes k} (markers : tapes.Markers)
    (i : Fin k) (tape : Tape) (marker : tape.StartInvariant) :
    (tapes.setWork i tape).Markers := by
  refine ⟨markers.1, fun j => ?_, markers.2.2⟩
  change (Function.update tapes.work i tape j).StartInvariant
  by_cases equal : j = i
  · subst j
    rw [Function.update_self]
    exact marker
  · rw [Function.update_of_ne equal]
    exact markers.2.1 j

/-- Moving parked or marked heads through a seam preserves markers. -/
theorem MachineTapes.Markers.after_seam {k : ℕ} {tapes : MachineTapes k}
    (markers : tapes.Markers) : tapes.advanceMarkers.Markers := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · change (transitionInput tapes.input).StartInvariant
    exact markers.1.move _
  · change (transitionTape (tapes.work i)).StartInvariant
    rw [transitionTape_of_startInvariant (markers.2.1 i)]
    exact markers.2.1 i
  · change (transitionTape tapes.output).StartInvariant
    rw [transitionTape_of_startInvariant markers.2.2]
    exact markers.2.2

/-- Advancing the marker heads keeps parked tapes parked. -/
theorem MachineTapes.Markers.parked_after_seam {k : ℕ} {tapes : MachineTapes k}
    (markers : tapes.Markers) : tapes.advanceMarkers.Parked := by
  refine ⟨⟨transitionInput_head_ge _ markers.1.1, markers.after_seam.1.2⟩, fun i => ?_, ?_⟩
  · exact ⟨one_le_head_transitionTape _ (markers.2.1 i).1, (markers.after_seam.2.1 i).2⟩
  · exact ⟨one_le_head_transitionTape _ markers.2.2.1, markers.after_seam.2.2.2⟩

/-- Moving the marker heads through a seam preserves register capacity. -/
theorem MachineTapes.RegistersFit.after_seam {k cap : ℕ} {tapes : MachineTapes k}
    (fit : tapes.RegistersFit cap) (pos : 1 ≤ cap) (markers : tapes.Markers) :
    tapes.advanceMarkers.RegistersFit cap := by
  intro i
  change (transitionTape (tapes.work i)).head ≤ cap ∧
    ∀ j, cap < j → (transitionTape (tapes.work i)).cells j = Γ.blank
  rw [transitionTape_of_startInvariant (markers.2.1 i)]
  exact ⟨max_le (fit i).1 pos, (fit i).2⟩

/-- Rewinding retains all register contents and sets just the selected head to one. -/
def MachineTapes.rewindAt {k : ℕ} (tapes : MachineTapes k) (i : Fin k) : MachineTapes k :=
  tapes.setWork i ⟨1, (tapes.work i).cells⟩

/-- Updating a work register changes the tape at its named index. -/
@[simp] theorem MachineTapes.setWork_at {k : ℕ} (tapes : MachineTapes k) (i : Fin k)
    (tape : Tape) : (tapes.setWork i tape).work i = tape :=
  by
    change Function.update tapes.work i tape i = tape
    rw [Function.update_self]

/-- Updating one work register preserves every other tape. -/
theorem MachineTapes.setWork_elsewhere {k : ℕ} (tapes : MachineTapes k) {i j : Fin k}
    (different : j ≠ i) (tape : Tape) : (tapes.setWork i tape).work j = tapes.work j :=
  by
    change Function.update tapes.work i tape j = tapes.work j
    rw [Function.update_of_ne different]

/-- A head repositioning to cell one preserves register capacity. -/
theorem MachineTapes.RegistersFit.rewindAt {k cap : ℕ} {tapes : MachineTapes k}
    (fit : tapes.RegistersFit cap) (i : Fin k) (pos : 1 ≤ cap) :
    (tapes.rewindAt i).RegistersFit cap :=
  fit.setWork i _ pos (fit i).2

/-- Rewinding a register preserves tape markers. -/
theorem MachineTapes.Markers.rewindAt {k : ℕ} {tapes : MachineTapes k}
    (markers : tapes.Markers) (i : Fin k) : (tapes.rewindAt i).Markers :=
  markers.setWork i _ (markers.2.1 i)

/-- Rewinding a register to cell one preserves parking. -/
theorem MachineTapes.Parked.rewindAt {k : ℕ} {tapes : MachineTapes k}
    (parked : tapes.Parked) (i : Fin k) : (tapes.rewindAt i).Parked :=
  tapes.setWork_parked parked ⟨le_rfl, (parked.2.1 i).2⟩

/-- Rewinding an encoded result leaves its register word. -/
theorem MachineTapes.rewindAt_eq_registerWord {k : ℕ} {tapes : MachineTapes k}
    {i : Fin k} {word : List Bool} (cells : (tapes.work i).cells = (registerWord word).cells) :
    (tapes.rewindAt i).work i = registerWord word := by
  rw [MachineTapes.rewindAt, MachineTapes.setWork_at]
  exact Tape.ext rfl cells

end RelativizedClasses
