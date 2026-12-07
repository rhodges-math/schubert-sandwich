import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.BoundedApplyFrame
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairWorkRegisters
import Complexitylib.Classes.P.NormalForm

/-! # Running short word transducers inside a larger indexed computation -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The work tape carrying a callback's virtual input. -/
def callbackInputTape (count : ℕ) : Fin (count + 2) := Fin.castSucc (Fin.last count)

private theorem virtualInput_step {count : ℕ} {machine : TM count}
    {before after : Cfg (count + 2) machine.applyTM.Q}
    (marker : (before.work (callbackInputTape count)).StartInvariant)
    (step : machine.applyTM.step before = some after) :
    (after.work (callbackInputTape count)).cells =
      (before.work (callbackInputTape count)).cells := by
  have active := state_ne_qhalt_of_step step
  simp only [TM.step, active, ite_false, Option.some.injEq] at step
  have hl : (callbackInputTape count).val < count + 1 := by simp [callbackInputTape]
  have idx : (⟨(callbackInputTape count).val, hl⟩ : Fin (count + 1)) = Fin.last count := rfl
  let tape := before.work (callbackInputTape count)
  change tape.StartInvariant at marker
  let update := machine.applyTM.δ before.state before.input.read
    (fun i => (before.work i).read) before.output.read
  let direction := update.2.2.2.2.1 (callbackInputTape count)
  have write : update.2.1 (callbackInputTape count) = readBackWrite tape.read := by
    have notWork : ¬ (callbackInputTape count).val < count := Nat.lt_irrefl count
    simp only [update, TM.applyTM, TM.retargetOutput, hl, dite_eq_left,
      TM.retargetInputStarted, TM.retargetInput, notWork]
    rfl
  have render : ∃ dir, (after.work (callbackInputTape count)).cells =
      (tape.writeAndMove (readBackWrite tape.read).toΓ dir).cells := by
    refine ⟨direction, ?_⟩
    rw [← step]
    change (tape.writeAndMove (update.2.1 (callbackInputTape count)).toΓ direction).cells = _
    rw [write]
  obtain ⟨dir, stepCells⟩ := render
  by_cases atZero : tape.head = 0
  · exact stepCells.trans (tape_readBackWrite_preserves tape dir (.inl atZero))
  · exact stepCells.trans (tape_readBackWrite_preserves tape dir
      (.inr (marker.read_ne_start (Nat.pos_of_ne_zero atZero))))

/-- A short callback may move its virtual input head, while preserving every cell of its input. -/
theorem callbackInput_cells {count : ℕ} {machine : TM count}
    {before after : Cfg (count + 2) machine.applyTM.Q}
    (marker : CfgStartInvariant before)
    (run : machine.applyTM.reaches before after) :
    (after.work (callbackInputTape count)).cells =
      (before.work (callbackInputTape count)).cells := by
  induction run with
  | refl => rfl
  | tail prior step ih =>
    obtain ⟨time, timed⟩ := machine.applyTM.reaches_to_reachesIn prior
    have midInvariant := reachesIn_startInvariant timed marker.1 marker.2.1 marker.2.2
    exact (virtualInput_step (midInvariant.2.1 _) step).trans ih

/-- The machine and its polynomial resource bound realizing a short register transform. -/
structure RegisterTransform (f : List Bool → List Bool) where
  /-- Internal scratch tapes, excluding the input and result registers. -/
  workCount : ℕ
  /-- The deterministic transducer. -/
  machine : TM workCount
  /-- The time bound as a natural-coefficient polynomial. -/
  timeBound : Polynomial ℕ
  /-- Correct values and running time on every word. -/
  computes : machine.ComputesInTime f timeBound.eval

/-- Choose the usual polynomial-time machine for a certified register transform. -/
noncomputable def registerTransform {f : List Bool → List Bool} (polytime : f ∈ FP) :
    RegisterTransform f :=
  let witness := (mem_FP_iff_computesInTime_polynomial.mp polytime)
  let k := Classical.choose witness
  let rest := Classical.choose_spec witness
  let tm := Classical.choose rest
  let timed := Classical.choose_spec rest
  ⟨k, tm, Classical.choose timed, Classical.choose_spec timed⟩

/-- The standard work-to-work entry with the expected input word and blank scratch. -/
def shortCallbackEntry {count : ℕ} (machine : TM count) (input : Tape) (word : List Bool) :
    MachineTapes (count + 2) := ⟨input, machine.applyPre word input, parkedBlank⟩

/-- A polynomial-time callable register machine, with exact workspace, scratch and source cells. -/
theorem RegisterTransform.run {f : List Bool → List Bool} (operation : RegisterTransform f)
    (word : List Bool) (input : Tape) (parked : Parked input)
    (invariant : input.StartInvariant) (inputLength : ℕ) (fit : input.head ≤ inputLength + 1)
    (capacity : ℕ) (wordFits : word.length ≤ capacity)
    (timeFits : 1 + operation.timeBound.eval word.length ≤ capacity) :
    ∃ last,
      WorkspaceBetween operation.machine.applyTM
        (shortCallbackEntry operation.machine input word) last inputLength capacity ∧
      last.input = input ∧ last.output = parkedBlank ∧
      (last.work (Fin.last (operation.workCount + 1))).HasOutput (f word) ∧
      (last.work (callbackInputTape operation.workCount)).cells = (registerWord word).cells ∧
      ∀ i, (last.work i).StartInvariant ∧ (last.work i).head ≤ capacity ∧
        ∀ j, capacity < j → (last.work i).cells j = Γ.blank := by
  let machine := operation.machine
  let start := shortCallbackEntry machine input word
  have checked := applyTM_hoareTime_frame machine operation.computes word input parked invariant
    capacity wordFits timeFits
  obtain ⟨finish, time, spent, trace, halt, sameInput, sameOutput, value, scratch⟩ :=
    checked input start.work parkedBlank ⟨rfl, rfl, rfl⟩
  let last : MachineTapes (operation.workCount + 2) := ⟨finish.input, finish.work, finish.output⟩
  have markers : CfgStartInvariant (start.atState machine.applyTM.qstart) :=
    ⟨invariant, applyPre_startInvariant machine word input, startInvariant_initNil.move .right⟩
  have watched : (start.atState machine.applyTM.qstart).WithinDecisionSpace inputLength 1 := by
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · exact (applyPre_head machine word input i).le
    · change input.head ≤ _
      omega
    · change 1 ≤ 1 + 1
      omega
  have runWindow := reaches_window_of_timed_finish watched trace halt
  have used := callbackInput_cells markers (TM.reaches_of_reachesIn trace)
  refine ⟨last, ⟨fun cb h => decisionWindow_mono (runWindow cb h) (by omega),
    time, ?_⟩, sameInput, sameOutput, value, ?_, scratch⟩
  · change operation.machine.applyTM.reachesIn time
      (start.atState machine.applyTM.qstart)
      ⟨operation.machine.applyTM.qhalt, finish.input, finish.work, finish.output⟩
    have had : finish.state = operation.machine.applyTM.qhalt := halt
    have endpoint :
        (⟨operation.machine.applyTM.qhalt, finish.input, finish.work, finish.output⟩ :
          Cfg (operation.workCount + 2) operation.machine.applyTM.Q) = finish :=
      Cfg.ext had.symm rfl rfl rfl
    rw [endpoint]
    exact trace
  · rw [show (last.work (callbackInputTape operation.workCount)).cells =
      (finish.work (callbackInputTape operation.workCount)).cells from rfl, used]
    change (machine.applyPre word input (Fin.castSucc (Fin.last operation.workCount))).cells = _
    rw [TM.applyPre, Fin.snoc_castSucc]
    simp only [TM.retargetInputStartedCfg, Fin.val_last, lt_self_iff_false, ite_false]
    rfl

end RelativizedClasses
