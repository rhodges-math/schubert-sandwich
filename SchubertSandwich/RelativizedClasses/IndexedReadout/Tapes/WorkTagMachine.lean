import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.ComposeWorkspace
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! # Branching on a compact tag without using the output tape -/

namespace RelativizedClasses

open Complexity Complexity.TM

private def idleTransition {k : ℕ} {State : Type} (state : State) (input output : Γ)
    (work : Fin k → Γ) (advance : Fin k → Bool) :
    State × (Fin k → Γw) × Γw × Dir3 × (Fin k → Dir3) × Dir3 :=
  (state, readBackWrite ∘ work, readBackWrite output, idleDir input,
    fun i => if advance i then .right else idleDir (work i), idleDir output)

private theorem idleTransition_marker {k : ℕ} {State : Type} (state : State) (input output : Γ)
    (work : Fin k → Γ) (advance : Fin k → Bool) :
    let result := idleTransition state input output work advance
    (input = Γ.start → result.2.2.2.1 = .right) ∧
    (∀ i, work i = Γ.start → result.2.2.2.2.1 i = .right) ∧
    (output = Γ.start → result.2.2.2.2.2 = .right) := by
  refine ⟨idleDir_right_of_start, ?_, idleDir_right_of_start⟩
  intro i marker
  simp [idleTransition, marker, idleDir]

/-- Read and consume a one-bit work-tape tag, execute that branch, then halt. -/
def workTagTM {k : ℕ} (tag : Fin k) (onOne onZero : TM k) : TM k where
  Q := Option (Option (onOne.Q ⊕ onZero.Q))
  qstart := none
  qhalt := some none
  δ state input work output :=
    match state with
    | none => idleTransition
        (some (some (if work tag = Γ.one then .inl onOne.qstart else .inr onZero.qstart)))
        input output work (fun i => decide (i = tag))
    | some none => idleTransition (some none) input output work (fun _ => false)
    | some (some (.inl q)) =>
      if q = onOne.qhalt then idleTransition (some none) input output work (fun _ => false)
      else
        let next := onOne.δ q input work output
        (some (some (.inl next.1)), next.2)
    | some (some (.inr q)) =>
      if q = onZero.qhalt then idleTransition (some none) input output work (fun _ => false)
      else
        let next := onZero.δ q input work output
        (some (some (.inr next.1)), next.2)
  δ_right_of_start := by
    intro state input work output
    cases state with
    | none =>
      exact idleTransition_marker
        (some (some (if work tag = Γ.one then Sum.inl onOne.qstart else Sum.inr onZero.qstart)))
        input output work (fun i => decide (i = tag))
    | some state =>
      cases state with
      | none =>
        exact idleTransition_marker (some none : Option (Option (onOne.Q ⊕ onZero.Q)))
          input output work (fun _ => false)
      | some chosen =>
        cases chosen with
        | inl q =>
          by_cases stop : q = onOne.qhalt
          · simpa [stop] using idleTransition_marker
              (some none : Option (Option (onOne.Q ⊕ onZero.Q))) input output work (fun _ => false)
          · simpa [stop] using onOne.δ_right_of_start q input work output
        | inr q =>
          by_cases stop : q = onZero.qhalt
          · simpa [stop] using idleTransition_marker
              (some none : Option (Option (onOne.Q ⊕ onZero.Q))) input output work (fun _ => false)
          · simpa [stop] using onZero.δ_right_of_start q input work output

/-- The work-tag test starts the selected subroutine on one further tag cell. -/
def workTagBranchEntry {k : ℕ} (tag : Fin k) (branch : TM k)
    (input : Tape) (work : Fin k → Tape) (output : Tape) : Cfg k branch.Q :=
  ⟨branch.qstart, transitionInput input,
    fun i => if i = tag then (work i).move .right else transitionTape (work i),
    transitionTape output⟩

/-- Embed the one-branch configuration in the dispatch machine. -/
def workTagWrapOne {k : ℕ} (tag : Fin k) (one zero : TM k) (c : Cfg k one.Q) :
    Cfg k (workTagTM tag one zero).Q :=
  ⟨some (some (.inl c.state)), c.input, c.work, c.output⟩

/-- Embed the zero-branch configuration in the dispatch machine. -/
def workTagWrapZero {k : ℕ} (tag : Fin k) (one zero : TM k) (c : Cfg k zero.Q) :
    Cfg k (workTagTM tag one zero).Q :=
  ⟨some (some (.inr c.state)), c.input, c.work, c.output⟩

/-- Embedding the one branch preserves each machine transition. -/
theorem workTagWrapOne_step {k : ℕ} (tag : Fin k) (one zero : TM k)
    {before after : Cfg k one.Q} (step : one.step before = some after) :
    (workTagTM tag one zero).step (workTagWrapOne tag one zero before) =
      some (workTagWrapOne tag one zero after) := by
  have active := state_ne_qhalt_of_step step
  simp only [TM.step, active, ite_false, Option.some.injEq] at step
  subst after
  simp [TM.step, workTagTM, workTagWrapOne, active]

/-- Embedding the zero branch preserves each machine transition. -/
theorem workTagWrapZero_step {k : ℕ} (tag : Fin k) (one zero : TM k)
    {before after : Cfg k zero.Q} (step : zero.step before = some after) :
    (workTagTM tag one zero).step (workTagWrapZero tag one zero before) =
      some (workTagWrapZero tag one zero after) := by
  have active := state_ne_qhalt_of_step step
  simp only [TM.step, active, ite_false, Option.some.injEq] at step
  subst after
  simp [TM.step, workTagTM, workTagWrapZero, active]

private theorem tag_advance_eq {tape : Tape} (invariant : tape.StartInvariant) :
    tape.writeAndMove (readBackWrite tape.read).toΓ .right = tape.move .right := by
  apply Tape.ext
  · simp [Tape.writeAndMove, Tape.move, Tape.write_head]
  · by_cases zero : tape.head = 0
    · exact tape_readBackWrite_preserves _ _ (.inl zero)
    · exact tape_readBackWrite_preserves _ _ (.inr (invariant.read_ne_start (by omega)))

/-- The first dispatch step selects the branch stored in the tag register. -/
theorem workTag_start {k : ℕ} (tag : Fin k) (one zero : TM k)
    (input output : Tape) (work : Fin k → Tape)
    (invariant : ∀ i, (work i).StartInvariant) :
    (workTagTM tag one zero).step ⟨(workTagTM tag one zero).qstart, input, work, output⟩ =
      some (if (work tag).read = Γ.one then
        workTagWrapOne tag one zero (workTagBranchEntry tag one input work output)
      else
        workTagWrapZero tag one zero (workTagBranchEntry tag zero input work output)) := by
  by_cases select : (work tag).read = Γ.one <;>
    simp only [TM.step, workTagTM, idleTransition, Function.comp_apply, select, ite_true, ite_false,
      reduceCtorEq, Option.some.injEq, workTagWrapOne, workTagWrapZero, workTagBranchEntry,
      transitionInput, transitionTape, Cfg.mk.injEq, true_and, and_true]
  all_goals
    funext i
    by_cases isTag : i = tag
    · simp only [isTag, decide_true, ite_true]
      exact tag_advance_eq (invariant _)
    · simp only [isTag, decide_false, Bool.false_eq_true, ite_false]

/-- End the protocol with a final idle step. -/
def workTagFinished {k : ℕ} (tag : Fin k) (one zero : TM k) {Q : Type} (c : Cfg k Q) :
    Cfg k (workTagTM tag one zero).Q :=
  ⟨(workTagTM tag one zero).qhalt, transitionInput c.input, fun i => transitionTape (c.work i),
    transitionTape c.output⟩

/-- The one-branch timed trace consists of the tag test, the subroutine and one idle step. -/
theorem workTagTM_one_run {k time : ℕ} (tag : Fin k) (one zero : TM k)
    (input output : Tape) (work : Fin k → Tape) (invariant : ∀ i, (work i).StartInvariant)
    (select : (work tag).read = Γ.one) {finish : Cfg k one.Q}
    (run : one.reachesIn time (workTagBranchEntry tag one input work output) finish)
    (halt : one.halted finish) :
    (workTagTM tag one zero).reachesIn (1 + time + 1)
      ⟨(workTagTM tag one zero).qstart, input, work, output⟩
      (workTagFinished tag one zero finish) := by
  have start := workTag_start tag one zero input output work invariant
  rw [ite_eq_left select] at start
  have main := reachesIn_map (tm' := workTagTM tag one zero) (workTagWrapOne tag one zero)
    (fun _ _ => workTagWrapOne_step tag one zero) run
  have stop : (workTagTM tag one zero).step (workTagWrapOne tag one zero finish) =
      some (workTagFinished tag one zero finish) := by
    change finish.state = one.qhalt at halt
    simp [TM.step, workTagTM, workTagWrapOne, workTagFinished, halt, idleTransition,
      transitionInput, transitionTape]
  exact reachesIn_trans _ (reachesIn_trans _ (.step start .zero) main) (.step stop .zero)

/-- The zero-branch timed trace consists of the same two fixed seam steps. -/
theorem workTagTM_zero_run {k time : ℕ} (tag : Fin k) (one zero : TM k)
    (input output : Tape) (work : Fin k → Tape) (invariant : ∀ i, (work i).StartInvariant)
    (select : (work tag).read ≠ Γ.one) {finish : Cfg k zero.Q}
    (run : zero.reachesIn time (workTagBranchEntry tag zero input work output) finish)
    (halt : zero.halted finish) :
    (workTagTM tag one zero).reachesIn (1 + time + 1)
      ⟨(workTagTM tag one zero).qstart, input, work, output⟩
      (workTagFinished tag one zero finish) := by
  have start := workTag_start tag one zero input output work invariant
  rw [ite_eq_right select] at start
  have main := reachesIn_map (tm' := workTagTM tag one zero) (workTagWrapZero tag one zero)
    (fun _ _ => workTagWrapZero_step tag one zero) run
  have stop : (workTagTM tag one zero).step (workTagWrapZero tag one zero finish) =
      some (workTagFinished tag one zero finish) := by
    change finish.state = zero.qhalt at halt
    simp [TM.step, workTagTM, workTagWrapZero, workTagFinished, halt, idleTransition,
      transitionInput, transitionTape]
  exact reachesIn_trans _ (reachesIn_trans _ (.step start .zero) main) (.step stop .zero)

end RelativizedClasses
