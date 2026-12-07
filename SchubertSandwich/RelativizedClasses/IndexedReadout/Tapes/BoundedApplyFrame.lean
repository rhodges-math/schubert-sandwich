import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.BoundedDescriptorCall

/-! # Reclaiming the scratch of a bounded-space callback -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A cell beyond the work head's window is untouched, independently of the run's duration. -/
theorem work_cells_outside_window {k : ℕ} {machine : TM k} {entry finish : Cfg k machine.Q}
    {inputLength window : ℕ} (run : machine.reaches entry finish)
    (safe : ∀ reached, machine.reaches entry reached →
      reached.WithinDecisionSpace inputLength window)
    (tape : Fin k) {cell : ℕ} (outside : window < cell) :
    (finish.work tape).cells cell = (entry.work tape).cells cell := by
  induction run with
  | refl => rfl
  | tail priorRun step ih =>
    rw [work_cells_ne_of_step step tape (by
      have h := (safe _ priorRun).1.1 tape
      omega), ih]

/-- The retargeted callback starts at the standard parked work-to-work entry. -/
theorem boundedApply_entry {k : ℕ} (machine : TM k) (packet : List Bool) (realInput : Tape) :
    (TM.retargetInputStarted machine).retargetCfg
        (TM.retargetInputStartedCfg machine packet realInput) =
      (⟨(TM.applyTM machine).qstart, realInput, TM.applyPre machine packet realInput,
        parkedBlank⟩ : Cfg (k + 2) (TM.applyTM machine).Q) := rfl

/-- A pointwise workspace contract gives a terminating callable machine and certifies that every
cell outside the bounded scratch block stays blank. -/
theorem boundedApply_run {k : ℕ} (machine : TM k) {packet answer : List Bool} {space : ℕ}
    (nonterminal : machine.qstart ≠ machine.qhalt)
    (writes : TranscribesWithin machine packet answer space)
    (realInput : Tape) (parked : Parked realInput) (inputInvariant : realInput.StartInvariant)
    (inputLength : ℕ)
    (realHead : max realInput.head 1 ≤ inputLength + (packet.length + space + 1) + 1) :
    let bound := packet.length + space + 2
    let runMachine := TM.applyTM machine
    let entry : Cfg (k + 2) runMachine.Q :=
      ⟨runMachine.qstart, realInput, TM.applyPre machine packet realInput, parkedBlank⟩
    (∀ reached, runMachine.reaches entry reached →
      reached.WithinDecisionSpace inputLength bound) ∧
    ∃ finish duration, runMachine.reachesIn duration entry finish ∧ runMachine.halted finish ∧
      finish.input = realInput ∧ finish.output = parkedBlank ∧
      (finish.work (Fin.last (k + 1))).HasOutput answer ∧
      ∀ i, (finish.work i).StartInvariant ∧ (finish.work i).head ≤ bound ∧
        ∀ j, bound < j → (finish.work i).cells j = Γ.blank := by
  have called := boundedDescriptorCall machine nonterminal writes realInput inputInvariant
    inputLength realHead
  rw [boundedApply_entry] at called
  obtain ⟨safe, finish, reached, halt, result, realOutput⟩ := called
  obtain ⟨duration, timed⟩ := (TM.applyTM machine).reaches_to_reachesIn reached
  have sameInput := reachesIn_input_eq_of_idlesInput (applyTM_idlesInput machine) timed parked
  have sameInvariant := reachesIn_startInvariant timed inputInvariant
    (fun i => applyPre_startInvariant machine packet realInput i)
    (show parkedBlank.StartInvariant from startInvariant_initNil.move .right)
  refine ⟨safe, finish, duration, timed, halt, sameInput, realOutput, result, fun i => ?_⟩
  refine ⟨sameInvariant.2.1 i, (safe _ reached).1.1 i, fun j beyond => ?_⟩
  rw [work_cells_outside_window reached safe i beyond]
  exact applyPre_cells_blank machine packet realInput i j (by omega)

end RelativizedClasses
