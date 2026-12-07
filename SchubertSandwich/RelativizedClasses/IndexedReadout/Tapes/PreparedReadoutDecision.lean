import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeBoundaries
import SchubertSandwich.RelativizedClasses.IndexedParallel

/-! # The transition from the raw input to a prepared circuit readout -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The initial tapes in the machine model all start at their left markers. -/
def initialMachineTapes (count : ℕ) (input : List Bool) : MachineTapes count :=
  ⟨Tape.init (input.map Γ.ofBool), fun _ => Tape.init [], Tape.init []⟩

/-- Park the raw input, blank work, and blank output at the first data cell. -/
def parkedMachineTapes (count : ℕ) (input : List Bool) : MachineTapes count :=
  ⟨registerWord input, fun _ => parkedBlank, parkedBlank⟩

/-- The initial input, work, and output tapes have start markers. -/
theorem initialMachineTapes_markers (count : ℕ) (input : List Bool) :
    (initialMachineTapes count input).Markers :=
  ⟨startInvariant_initOfBool _, fun _ => startInvariant_initNil, startInvariant_initNil⟩

/-- The first step parks all tapes at once without scanning the raw input. -/
theorem parkInitialMachineTapes_run (count : ℕ) (input : List Bool) :
    WorkspaceBetween skipTM (initialMachineTapes count input) (parkedMachineTapes count input)
      input.length 1 := by
  have move : (skipTM (n := count)).step
      ((initialMachineTapes count input).atState skipTM.qstart) =
      some ((parkedMachineTapes count input).atState skipTM.qhalt) := by
    simp [TM.step, skipTM, initialMachineTapes, parkedMachineTapes, MachineTapes.atState,
      registerWord, parkedBlank, idleDir, Tape.read, Tape.init,
      Tape.writeAndMove, Tape.write, Tape.move]
  let origin := (initialMachineTapes count input).atState (skipTM (n := count)).qstart
  have fits : origin.WithinDecisionSpace input.length 0 := by
    exact ⟨⟨fun _ => le_rfl, Nat.zero_le _⟩, Nat.zero_le _⟩
  exact WorkspaceBetween.of_timed fits (.step move .zero)

/-- Compose a checked raw-input setup with an unbounded-time parked decision phase. -/
theorem decidesBitAfterSetup {n capacity : ℕ} (setup machine : TM n)
    (input : List Bool) (entry : MachineTapes n) (positive : 1 ≤ capacity)
    (parked : entry.Parked)
    (prepares : WorkspaceBetween setup (initialMachineTapes n input) entry input.length capacity)
    (space : ∀ cfg, machine.reaches (entry.atState machine.qstart) cfg →
      cfg.WithinDecisionSpace input.length capacity)
    (result : Bool) (produces : ∃ cfg, machine.reaches (entry.atState machine.qstart) cfg ∧
      machine.halted cfg ∧ cfg.output.cells 1 = Γ.ofBool result) :
    DecidesBitWithin (seqTM setup machine) input result capacity := by
  obtain ⟨initTime, init⟩ := prepares.2
  obtain ⟨finish, reached, halt, verdict⟩ := produces
  obtain ⟨time, run⟩ := machine.reaches_to_reachesIn reached
  have matchSeam : (⟨machine.qstart, transitionInput entry.input,
      fun i => transitionTape (entry.work i), transitionTape entry.output⟩ :
      Cfg n machine.Q) = entry.atState machine.qstart := by
    change entry.advanceMarkers.atState machine.qstart = _
    rw [entry.advanceMarkers_eq parked]
  have finishRun : machine.reachesIn time
      ⟨machine.qstart, transitionInput entry.input, fun i => transitionTape (entry.work i),
        transitionTape entry.output⟩ finish := matchSeam.symm ▸ run
  have machineBound : ∀ cfg, machine.reaches
      ⟨machine.qstart, transitionInput entry.input, fun i => transitionTape (entry.work i),
        transitionTape entry.output⟩ cfg → cfg.WithinDecisionSpace input.length capacity := by
    rw [matchSeam]
    exact space
  have comp := seqTM_bounded_finish setup machine positive rfl
    ((initialMachineTapes_markers n input).cfg _) init rfl prepares.1
    finishRun halt machineBound
  refine ⟨comp.1, phase2Wrap setup machine finish, TM.reaches_of_reachesIn comp.2.1,
    comp.2.2, verdict⟩

end RelativizedClasses
