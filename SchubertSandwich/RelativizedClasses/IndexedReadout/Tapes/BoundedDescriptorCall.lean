import SchubertSandwich.RelativizedClasses.IndexedParallel
import Complexitylib.Models.TuringMachine.Combinators.Apply
import Complexitylib.Models.TuringMachine.Combinators.Internal.RetargetWindow

/-! # Calling a descriptor machine on a compact work-tape packet -/

namespace RelativizedClasses

open Complexity

private theorem reaches_from_started {k : ℕ} (machine : TM k) (packet : List Bool)
    (nonterminal : machine.qstart ≠ machine.qhalt) {finish : Cfg k machine.Q}
    (reached : machine.reaches (machine.initCfg packet) finish) (halted : machine.halted finish) :
    ∃ steps, machine.reachesIn steps (machine.startedCfg packet nonterminal) finish := by
  obtain ⟨steps, trace⟩ := machine.reaches_to_reachesIn reached
  cases steps with
  | zero =>
    have finish_eq := (TM.reachesIn_zero_iff).mp trace
    rw [← finish_eq] at halted
    exact (nonterminal halted).elim
  | succ tail =>
    obtain ⟨afterFirst, first, rest⟩ := TM.reachesIn_succ_iff.mp trace
    have first_eq : afterFirst = machine.startedCfg packet nonterminal := by
      exact Option.some.inj (first.symm.trans (machine.step_initCfg_startedCfg packet nonterminal))
    rw [first_eq] at rest
    exact ⟨tail, rest⟩

/-- A pointwise space-bounded descriptor call can keep its input and output on scratch tapes.
The contract charges the relocated input and output, independently of the duration of the call. -/
theorem boundedDescriptorCall {k : ℕ} (machine : TM k) {packet answer : List Bool} {space : ℕ}
    (nonterminal : machine.qstart ≠ machine.qhalt)
    (writes : TranscribesWithin machine packet answer space)
    (realInput : Tape) (inputInvariant : realInput.StartInvariant)
    (inputLength : ℕ)
    (realHead : max realInput.head 1 ≤ inputLength + (packet.length + space + 1) + 1) :
    let entry := (TM.retargetInputStarted machine).retargetCfg
      (TM.retargetInputStartedCfg machine packet realInput)
    (∀ reached, (machine.applyTM).reaches entry reached →
      reached.WithinDecisionSpace inputLength (packet.length + space + 2)) ∧
    ∃ finish, (machine.applyTM).reaches entry finish ∧ (machine.applyTM).halted finish ∧
      (finish.work (Fin.last (k + 1))).HasOutput answer ∧ finish.output = TM.parkedBlank := by
  let prepared := machine.startedCfg packet nonterminal
  have hInput : prepared.input.StartInvariant := by
    rw [show prepared.input = (Tape.init (packet.map Γ.ofBool)).move .right from
      machine.startedCfg_input_eq packet nonterminal]
    exact (TM.startInvariant_initOfBool packet).move .right
  have hWork : ∀ i, (prepared.work i).StartInvariant := by
    intro i
    rw [show prepared.work i = (Tape.init []).move .right from
      machine.startedCfg_work_eq_init_move_right packet nonterminal i]
    exact TM.startInvariant_initNil.move .right
  have hOutput : prepared.output.StartInvariant := by
    rw [show prepared.output = (Tape.init []).move .right from
      machine.startedCfg_output_eq_init_move_right packet nonterminal]
    exact TM.startInvariant_initNil.move .right
  have hspace : ∀ cfg, machine.reaches prepared cfg → cfg.WithinDecisionSpace packet.length space :=
    fun cfg reached =>
      writes.1 cfg (Relation.ReflTransGen.head
        (machine.step_initCfg_startedCfg packet nonterminal) reached)
  dsimp only
  rw [machine.retargetInputStartedCfg_eq_retargetWrap packet realInput nonterminal]
  refine ⟨?_, ?_⟩
  · exact machine.applyTM_keepsWindow_of_reaches realInput prepared hspace hInput hWork
      hOutput inputInvariant le_rfl realHead
  · obtain ⟨finish, reached, halted, output⟩ := writes.2
    obtain ⟨steps, trace⟩ := reaches_from_started machine packet nonterminal reached halted
    obtain ⟨realFinish, retargetTrace⟩ := machine.retargetInput_reachesIn_of_reachesIn
      trace hInput hWork hOutput realInput
    let inputMachine := TM.retargetInputStarted machine
    have sameTrace := machine.retargetInputStarted_reachesIn_of_retargetInput retargetTrace
    have framed := inputMachine.retargetOutput_reachesIn_retargetCfg_frame sameTrace
    refine ⟨_, TM.reaches_of_reachesIn framed, halted, ?_, rfl⟩
    let finalCfg : Cfg (k + 1) inputMachine.Q := machine.retargetWrap realFinish finish
    exact (congrArg (fun tape => tape.HasOutput answer)
      (TM.retargetCfg_work_last inputMachine finalCfg)).mpr output

/-- A machine producing a nonempty descriptor must take a step from its initial state. -/
theorem transcribesWithin_qstart_ne_qhalt {k : ℕ} {machine : TM k}
    {packet answer : List Bool} {space : ℕ} (writes : TranscribesWithin machine packet answer space)
    (nonempty : 0 < answer.length) : machine.qstart ≠ machine.qhalt := by
  intro stopped
  obtain ⟨finish, reached, _, produced⟩ := writes.2
  obtain ⟨steps, trace⟩ := machine.reaches_to_reachesIn reached
  have halted : machine.halted (machine.initCfg packet) := stopped
  have noSteps : steps ≤ 0 := machine.reachesIn_le_halt trace TM.reachesIn.zero halted
  have steps_eq := Nat.eq_zero_of_le_zero noSteps
  rw [steps_eq] at trace
  have finish_eq := TM.reachesIn_zero_iff.mp trace
  rw [← finish_eq] at produced
  have first := produced.1 0 nonempty
  change (Tape.init ([] : List Γ)).cells 1 = Γ.ofBool answer[0] at first
  rw [Tape.init_nil_cells_succ 0] at first
  exact Γ.ofBool_ne_blank _ first.symm

end RelativizedClasses
