import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.ComposeWorkspace
import Complexitylib.Models.TuringMachine.Frame

/-! # Exact tape boundaries for workspace-bounded subroutines -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Tapes shared by adjacent machine phases. -/
structure MachineTapes (count : ℕ) where
  /-- The raw read-only tape. -/
  input : Tape
  /-- The workspace registers and internal scratch. -/
  work : Fin count → Tape
  /-- The final decision tape, usually parked blank until the last phase. -/
  output : Tape

/-- The configuration at a prescribed controller state with these tapes. -/
def MachineTapes.atState {count : ℕ} {Q : Type} (tapes : MachineTapes count) (state : Q) :
    Cfg count Q :=
  ⟨state, tapes.input, tapes.work, tapes.output⟩

/-- The parked input and all work/output markers are preserved by a phase. -/
def MachineTapes.Parked {count : ℕ} (tapes : MachineTapes count) : Prop :=
  TM.Parked tapes.input ∧ (∀ i, TM.Parked (tapes.work i)) ∧ TM.Parked tapes.output

private theorem parked_startInvariant {tape : Tape} (parked : TM.Parked tape)
    (marker : tape.cells 0 = Γ.start) : tape.StartInvariant := ⟨marker, parked.2⟩

/-- Exact all-reachable workspace and termination between two specified tape frames. -/
def WorkspaceBetween {count : ℕ} (machine : TM count) (first last : MachineTapes count)
    (inputLength space : ℕ) : Prop :=
  (∀ c, machine.reaches (first.atState machine.qstart) c →
    c.WithinDecisionSpace inputLength space) ∧
  ∃ time, machine.reachesIn time (first.atState machine.qstart) (last.atState machine.qhalt)

/-- Nothing in a run depends on an upper bound larger than the one already proved. -/
theorem WorkspaceBetween.mono {count : ℕ} {machine : TM count}
    {first last : MachineTapes count} {inputLength space larger : ℕ}
    (between : WorkspaceBetween machine first last inputLength space) (le : space ≤ larger) :
    WorkspaceBetween machine first last inputLength larger :=
  ⟨fun c h => decisionWindow_mono (between.1 c h) le, between.2⟩

/-- Exact timed subroutine contracts give an all-prefix workspace bound by the number of steps. -/
theorem WorkspaceBetween.of_timed {count : ℕ} {machine : TM count}
    {first last : MachineTapes count} {inputLength initialSpace time : ℕ}
    (fits : (first.atState machine.qstart).WithinDecisionSpace inputLength initialSpace)
    (timed : machine.reachesIn time (first.atState machine.qstart) (last.atState machine.qhalt)) :
    WorkspaceBetween machine first last inputLength (initialSpace + time) :=
  ⟨reaches_window_of_timed_finish fits timed rfl, time, timed⟩

/-- The standard seam advances only tapes parked on their left markers. -/
def MachineTapes.advanceMarkers {count : ℕ} (tapes : MachineTapes count) : MachineTapes count :=
  ⟨transitionInput tapes.input, fun i => transitionTape (tapes.work i), transitionTape tapes.output⟩

/-- A seam between subprograms keeps every already parked tape unchanged. -/
theorem MachineTapes.advanceMarkers_eq {count : ℕ} {tapes : MachineTapes count}
    (parked : tapes.Parked) : tapes.advanceMarkers = tapes := by
  cases tapes
  simp only [MachineTapes.Parked] at parked
  simp only [MachineTapes.advanceMarkers, MachineTapes.mk.injEq]
  exact ⟨transitionInput_eq_self parked.1.read_ne_start,
    funext fun i => transitionTape_eq_self (parked.2.1 i).read_ne_start,
    transitionTape_eq_self parked.2.2.read_ne_start⟩

/-- Join two checked programs at their exact shared phase boundary, charging one space window. -/
theorem WorkspaceBetween.seq {count : ℕ} {left right : TM count}
    {first middle last : MachineTapes count} {inputLength space : ℕ}
    (positive : 1 ≤ space) (invariant : CfgStartInvariant (first.atState left.qstart))
    (firstRun : WorkspaceBetween left first middle inputLength space)
    (secondRun : WorkspaceBetween right middle.advanceMarkers last inputLength space) :
    WorkspaceBetween (seqTM left right) first last inputLength space := by
  obtain ⟨timeLeft, runLeft⟩ := firstRun.2
  obtain ⟨timeRight, runRight⟩ := secondRun.2
  have both := seqTM_bounded_finish left right positive rfl invariant runLeft rfl firstRun.1
    runRight rfl secondRun.1
  exact ⟨both.1, _, both.2.1⟩

/-- Join two checked programs when the intermediate tapes are already parked. -/
theorem WorkspaceBetween.seq_parked {count : ℕ} {left right : TM count}
    {first middle last : MachineTapes count} {inputLength space : ℕ}
    (positive : 1 ≤ space) (invariant : CfgStartInvariant (first.atState left.qstart))
    (parked : middle.Parked) (firstRun : WorkspaceBetween left first middle inputLength space)
    (secondRun : WorkspaceBetween right middle last inputLength space) :
    WorkspaceBetween (seqTM left right) first last inputLength space :=
  firstRun.seq positive invariant (by
    rw [middle.advanceMarkers_eq parked]
    exact secondRun)

end RelativizedClasses
