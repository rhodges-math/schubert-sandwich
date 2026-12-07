import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairWorkRegisters
import Complexitylib.Models.TuringMachine.Subroutines.CopyToVirtualInput
import Complexitylib.Models.TuringMachine.Subroutines.ResetTapes

/-! # Moving and clearing parked work registers -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Change one work register while preserving the read-only input and final output. -/
def MachineTapes.setWork {k : ℕ} (tapes : MachineTapes k) (slot : Fin k) (value : Tape) :
    MachineTapes k :=
  { tapes with work := Function.update tapes.work slot value }

/-- With input and output fixed, the work tapes determine the tape tuple. -/
theorem MachineTapes.ext_work {k : ℕ} {a b : MachineTapes k}
    (input : a.input = b.input) (work : ∀ i, a.work i = b.work i) (output : a.output = b.output) :
    a = b := by
  cases a
  cases b
  exact (MachineTapes.mk.injEq _ _ _ _ _ _).mpr ⟨input, funext work, output⟩

/-- Updating a parked register with another parked tape preserves parking. -/
theorem MachineTapes.setWork_parked {k : ℕ} {tapes : MachineTapes k}
    (before : tapes.Parked) {i : Fin k} {tape : Tape} (now : TM.Parked tape) :
    (tapes.setWork i tape).Parked := by
  refine ⟨before.1, fun j => ?_, before.2.2⟩
  by_cases same : j = i
  · subst j
    simpa [MachineTapes.setWork] using now
  · simpa [MachineTapes.setWork, Function.update_of_ne same] using before.2.1 j

/-- Return one register's head to cell one, preserving all of its cells. -/
theorem rewindWorkTM_between {k : ℕ} (idx : Fin k) (tapes : MachineTapes k)
    (inputLength space : ℕ)
    (parked : tapes.Parked) (start : (tapes.work idx).StartInvariant)
    (fits : (tapes.atState (rewindWorkTM idx).qstart).WithinDecisionSpace inputLength space) :
    WorkspaceBetween (rewindWorkTM idx) tapes
      (tapes.setWork idx ⟨1, (tapes.work idx).cells⟩) inputLength (space + (space + 2)) := by
  let P := fun (i : Tape) (w : Fin k → Tape) (o : Tape) =>
    i = tapes.input ∧ o = tapes.output ∧ (w idx).cells = (tapes.work idx).cells ∧
      ∀ j, j ≠ idx → w j = tapes.work j
  have h := rewindWorkTM_hoareTime_frame idx space (P := P) (by
    rintro _ _ _ _ _ _ ⟨eInput, eOutput, cells, elsewhere⟩ newCell _ newElse newInput
      newOutput newOutputHead
    exact ⟨newInput.trans eInput, (Tape.ext newOutputHead newOutput).trans eOutput,
      newCell.trans cells, fun j hj => (newElse j hj).trans (elsewhere j hj)⟩)
  obtain ⟨c, time, timed, run, halt, head, sameIn, sameOut, cells, rest⟩ :=
    h tapes.input tapes.work tapes.output
      ⟨start.1, start.2, fits.1.1 _, parked.1.read_ne_start, parked.2.2.read_ne_start,
        parked.2.2.1, fun j _ => ⟨(parked.2.1 j).read_ne_start, (parked.2.1 j).1⟩,
        rfl, rfl, rfl, fun _ _ => rfl⟩
  have atEnd : c = (tapes.setWork idx ⟨1, (tapes.work idx).cells⟩).atState
      (rewindWorkTM idx).qhalt := by
    refine Cfg.ext halt sameIn ?_ sameOut
    funext j
    by_cases equal : j = idx
    · subst j
      change c.work idx = Function.update tapes.work idx ⟨1, (tapes.work idx).cells⟩ idx
      rw [Function.update_self]
      exact Tape.ext head cells
    · simpa [MachineTapes.atState, MachineTapes.setWork, Function.update_of_ne equal] using
        rest j equal
  rw [atEnd] at run
  exact (WorkspaceBetween.of_timed fits run).mono (Nat.add_le_add_left timed _)

/-- Copy an advertised output into a fresh register, leaving its destination parked at cell one. -/
theorem copyToVirtualInputTM_between {k : ℕ} {src dst : Fin k} (unique : src ≠ dst)
    (tapes : MachineTapes k) (word : List Bool) (inputLength space : ℕ)
    (parked : tapes.Parked) (sourceHead : (tapes.work src).head = 1)
    (sourceWord : (tapes.work src).HasOutput word) (destBlank : tapes.work dst = parkedBlank)
    (fits : (tapes.atState (copyToVirtualInputTM src dst).qstart).WithinDecisionSpace
      inputLength space) :
    WorkspaceBetween (copyToVirtualInputTM src dst) tapes
      ((tapes.setWork dst (registerWord word)).setWork src
        ⟨word.length + 1, (tapes.work src).cells⟩) inputLength (space + (2 * word.length + 5)) := by
  have checked := copyToVirtualInputTM_hoareTime src dst unique word tapes.input tapes.work
    tapes.output sourceHead sourceWord (parked.2.1 src) destBlank parked.1 parked.2.2
    (fun i _ _ => parked.2.1 i)
  obtain ⟨c, time, elapsed, run, stop, input, work, output⟩ :=
    checked tapes.input tapes.work tapes.output ⟨rfl, rfl, rfl⟩
  have atEnd : c = ((tapes.setWork dst (registerWord word)).setWork src
      ⟨word.length + 1, (tapes.work src).cells⟩).atState (copyToVirtualInputTM src dst).qhalt :=
    Cfg.ext stop input work output
  rw [atEnd] at run
  exact (WorkspaceBetween.of_timed fits run).mono (Nat.add_le_add_left elapsed _)

/-- A bounded tape reset leaves the named count register and every retained tape unchanged. -/
theorem resetTapesTM_between {k : ℕ} (tapes : MachineTapes k) (targets : List (Fin k))
    (unique : targets.Nodup) (reg : Fin k) (outside : reg ∉ targets)
    (inputLength capacity : ℕ)
    (inputInvariant : tapes.input.StartInvariant) (inputParked : Parked tapes.input)
    (outputBlank : tapes.output = parkedBlank) (count : tapes.work reg = regTape capacity)
    (markers : ∀ i, i ≠ reg → (tapes.work i).StartInvariant)
    (retained : ∀ i, i ≠ reg → i ∉ targets → Parked (tapes.work i))
    (bounded : ∀ i, i ∈ targets →
      (tapes.work i).head ≤ capacity ∧ ∀ j, capacity < j → (tapes.work i).cells j = Γ.blank)
    (fits : (tapes.atState (resetTapesTM targets reg).qstart).WithinDecisionSpace
      inputLength capacity) :
    let reset : MachineTapes k :=
      { tapes with work := fun i => if i ∈ targets then parkedBlank else tapes.work i }
    WorkspaceBetween (resetTapesTM targets reg) tapes reset inputLength
      (capacity + (targets.length * (capacity + 4) + capacity * 4 + 8 + 1 +
        (targets.length * (capacity + 4) + 1))) := by
  let reset : MachineTapes k :=
    { tapes with work := fun i => if i ∈ targets then parkedBlank else tapes.work i }
  have checked := resetTapesTM_hoareTime_of_bounds targets unique reg outside capacity tapes.input
    tapes.work tapes.output inputInvariant inputParked outputBlank retained
  obtain ⟨d, time, elapsed, run, halt, input, output, blank, keepReg, keepOther⟩ :=
    checked tapes.input tapes.work tapes.output
      ⟨rfl, rfl, markers, bounded, count, fun _ _ _ => rfl⟩
  have atEnd : d = reset.atState (resetTapesTM targets reg).qhalt := by
    refine Cfg.ext halt input ?_ output
    funext i
    change d.work i = if i ∈ targets then parkedBlank else tapes.work i
    by_cases intended : i ∈ targets
    · rw [ite_eq_left intended]
      exact blank i intended
    · rw [ite_eq_right intended]
      by_cases isReg : i = reg
      · subst isReg
        exact keepReg.trans count.symm
      · exact keepOther i isReg intended
  rw [atEnd] at run
  exact (WorkspaceBetween.of_timed fits run).mono (Nat.add_le_add_left elapsed _)

end RelativizedClasses
