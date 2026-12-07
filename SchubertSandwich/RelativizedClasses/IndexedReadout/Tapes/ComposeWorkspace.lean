import Complexitylib.Models.TuringMachine.Combinators.Internal.Window

/-! # Composing concrete workspace-bounded runs -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A bound on a containing window also bounds all the heads in a smaller window. -/
theorem decisionWindow_mono {k inputLength smaller larger : ℕ} {Q : Type} {cfg : Cfg k Q}
    (fits : cfg.WithinDecisionSpace inputLength smaller) (order : smaller ≤ larger) :
    cfg.WithinDecisionSpace inputLength larger := by
  exact ⟨⟨fun i => (fits.1.1 i).trans order, by have := fits.1.2; omega⟩,
    by have := fits.2; omega⟩

/-- A timed cleanup following a long subroutine uses at most one extra cell per step. -/
theorem reaches_window_of_timed_finish {k : ℕ} {machine : TM k} {entry finish : Cfg k machine.Q}
    {inputLength space duration : ℕ} (fits : entry.WithinDecisionSpace inputLength space)
    (run : machine.reachesIn duration entry finish) (halt : machine.halted finish) :
    ∀ cfg, machine.reaches entry cfg → cfg.WithinDecisionSpace inputLength (space + duration) := by
  intro cfg reached
  obtain ⟨steps, priorRun⟩ := machine.reaches_to_reachesIn reached
  have steps_le := machine.reachesIn_le_halt priorRun run halt
  have heads := head_le_start_add_of_reachesIn machine priorRun
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have a := fits.1.1 i
    have b := heads.2.2 i
    omega
  · have a := fits.1.2
    have b := heads.1
    omega
  · have a := fits.2
    have b := heads.2.1
    omega

/-- The sequence of two terminating phases inherits their common window. This form fixes
the entry of each phase and imposes no running-time bound on either phase. -/
theorem seqTM_bounded_finish {k : ℕ} (left right : TM k)
    {first middle : Cfg k left.Q} {last : Cfg k right.Q}
    {inputLength space timeLeft timeRight : ℕ} (positive : 1 ≤ space)
    (start : first.state = left.qstart) (invariant : CfgStartInvariant first)
    (leftRun : left.reachesIn timeLeft first middle) (leftHalt : left.halted middle)
    (leftSafe : ∀ cfg, left.reaches first cfg → cfg.WithinDecisionSpace inputLength space)
    (rightRun : right.reachesIn timeRight
      ⟨right.qstart, transitionInput middle.input, fun i => transitionTape (middle.work i),
        transitionTape middle.output⟩ last)
    (rightHalt : right.halted last)
    (rightSafe : ∀ cfg, right.reaches
      ⟨right.qstart, transitionInput middle.input, fun i => transitionTape (middle.work i),
        transitionTape middle.output⟩ cfg → cfg.WithinDecisionSpace inputLength space) :
    let machine := seqTM left right
    let entry := phase1Wrap left right first
    let finish := phase2Wrap left right last
    (∀ cfg, machine.reaches entry cfg → cfg.WithinDecisionSpace inputLength space) ∧
      machine.reachesIn (timeLeft + 1 + timeRight) entry finish ∧ machine.halted finish := by
  refine ⟨?_, seqTM_reachesIn_of_reachesIn left right leftRun leftHalt rightRun,
    (phase2Wrap_halted_iff left right last).mpr rightHalt⟩
  have stable := seqTM_keepsWindowOn left right positive
    (pre₁ := fun cfg => cfg = first)
    (pre₂ := fun cfg => cfg =
      ⟨right.qstart, transitionInput middle.input, fun i => transitionTape (middle.work i),
        transitionTape middle.output⟩)
    (mid := fun input work output =>
      input = middle.input ∧ work = middle.work ∧ output = middle.output)
    (by rintro _ rfl; exact ⟨start, leftSafe _ Relation.ReflTransGen.refl, invariant⟩)
    (by rintro _ rfl; exact leftSafe)
    (by rintro _ rfl; exact ⟨middle, TM.reaches_of_reachesIn leftRun, leftHalt, rfl, rfl, rfl⟩)
    (by rintro _ rfl; exact rightSafe)
    (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; rfl)
  exact stable _ ⟨first, rfl, rfl⟩

end RelativizedClasses
