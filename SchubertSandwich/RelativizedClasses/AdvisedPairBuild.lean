import SchubertSandwich.RelativizedClasses.TimedOracleQuery
import Complexitylib.Models.TuringMachine.Subroutines.PairBuild
import Complexitylib.Models.TuringMachine.Combinators.Internal.SentinelStep
import Complexitylib.Models.TuringMachine.Subroutines.MoveLeftStep

/-! # Pairing an input with a separate advice tape

The first step moves initial heads past the left markers. The ordinary
pair builder then writes the paired word on the selected work tape.
Other work tapes and the output remain parked.
-/

namespace RelativizedClasses

open Complexity
open scoped Classical

private def parkHeadsTM (k : ℕ) : TM k where
  Q := Bool
  qstart := false
  qhalt := true
  δ := fun _ input work output => TM.allReadBack true input work output
  δ_right_of_start := fun _ => TM.rightOfStart_allReadBack

/-- Prepare a pair from the ordinary input and the separately initialized advice tape. -/
def advisedPairBuild {k : ℕ} (advice target : Fin (k + 2)) : TM (k + 2) :=
  TM.seqTM (parkHeadsTM (k + 2)) (TM.pairBuildTM advice target)

private theorem init_tape_transition (input : List Bool) :
    TM.transitionTape (Tape.init (input.map Γ.ofBool)) =
      (Tape.init (input.map Γ.ofBool)).move Dir3.right := by
  have h := TM.writeAndMove_readBack_of_startInvariant (Tape.init (input.map Γ.ofBool))
    (Tape.StartInvariant.init_ofBool input) Dir3.right
  have hr : (Tape.init (input.map Γ.ofBool)).read = Γ.start := rfl
  unfold TM.transitionTape
  rw [TM.idleDir_right_of_start hr]
  exact h

private theorem init_input_transition (input : List Bool) :
    TM.transitionInput (Tape.init (input.map Γ.ofBool)) =
      (Tape.init (input.map Γ.ofBool)).move Dir3.right := rfl

private theorem parked_init_read_ne (input : List Bool) :
    ((Tape.init (input.map Γ.ofBool)).move Dir3.right).read ≠ Γ.start :=
  Tape.init_ofBool_cells_ne_start input 1 le_rfl

private theorem parkHeads_step {n : ℕ} (c : Cfg n (parkHeadsTM n).Q) (hs : c.state = false) :
    (parkHeadsTM n).step c = some
      ⟨true, TM.transitionInput c.input, fun i => TM.transitionTape (c.work i),
        TM.transitionTape c.output⟩ := by
  simp [TM.step, parkHeadsTM, hs, TM.allReadBack, TM.transitionInput, TM.transitionTape]

/-- Pair building leaves the prepared pair, parked unused tapes, and ordinary
left-marker invariants. The bound includes the initial head move and phase change. -/
theorem advisedPairBuild_run {k : ℕ} (advice target : Fin (k + 2)) (hne : advice ≠ target)
    (x a : List Bool) :
    ∃ c t, t ≤ TM.pairBuildTime x.length a.length + 2 ∧
      (advisedPairBuild advice target).reachesIn t
        (advisedInitCfg (advisedPairBuild advice target) advice x a) c ∧
      (advisedPairBuild advice target).halted c ∧
      c.work target = (Tape.init ((pair x a).map Γ.ofBool)).move Dir3.right ∧
      (∀ i, i ≠ advice → i ≠ target → c.work i = (Tape.init []).move Dir3.right) ∧
      c.output = (Tape.init []).move Dir3.right ∧
      (c.work advice).StartInvariant := by
  let first := parkHeadsTM (k + 2)
  let last := TM.pairBuildTM advice target
  let initial := advisedInitCfg first advice x a
  let parked := fun bits : List Bool => (Tape.init (bits.map Γ.ofBool)).move Dir3.right
  let warm : Cfg (k + 2) first.Q :=
    ⟨true, parked x, fun i => parked (if i = advice then a else []), parked []⟩
  have hwstep : first.step initial = some warm := by
    have hs := parkHeads_step initial rfl
    rw [hs]
    refine congrArg some (Cfg.ext rfl (init_input_transition x) ?_ (init_tape_transition []))
    funext i
    change TM.transitionTape (Tape.init (if i = advice then a.map Γ.ofBool else [])) = _
    by_cases h : i = advice
    · exact (ite_eq_left h).symm ▸ (init_tape_transition a).trans (congrArg parked
        (ite_eq_left h).symm)
    · exact (ite_eq_right h).symm ▸ (init_tape_transition []).trans (congrArg parked
        (ite_eq_right h).symm)
  let ready : Cfg (k + 2) last.Q :=
    ⟨last.qstart, warm.input, warm.work, warm.output⟩
  have hi : TM.transitionInput warm.input = warm.input :=
    TM.transitionInput_eq_self (parked_init_read_ne x)
  have hw (i : Fin (k + 2)) : TM.transitionTape (warm.work i) = warm.work i :=
    TM.transitionTape_eq_self (parked_init_read_ne _)
  have ho : TM.transitionTape warm.output = warm.output :=
    TM.transitionTape_eq_self (parked_init_read_ne [])
  have hpre : ready.input = parked x ∧ ready.work advice = parked a ∧
    ready.work target = parked [] := by
    simp [ready, warm, hne.symm]
  obtain ⟨done, steps, hs, hr, hh, hpair⟩ :=
    (TM.pairBuildTM_hoareTime_all_started_initTape_move_right advice target hne x a)
      ready.input ready.work ready.output hpre
  have hcfg :
      ({state := last.qstart, input := TM.transitionInput warm.input,
        work := fun i => TM.transitionTape (warm.work i), output := TM.transitionTape warm.output} :
        Cfg (k + 2) last.Q) = ready := by
    simp [ready, hi, hw, ho]
  have hrun := TM.seqTM_reachesIn_of_reachesIn first last
    (TM.reachesIn.step hwstep TM.reachesIn.zero) (show first.halted warm from rfl)
    (show last.reachesIn steps _ done from hcfg.symm ▸ hr)
  let selected : Fin steps → Bool := fun _ => false
  have htrace := last.toNTM_trace_of_reachesIn hr hh le_rfl selected
  have hblank : done.output = (Tape.init []).move Dir3.right := by
    rw [← htrace]
    exact TM.pairBuildTM_trace_preserves_output advice target steps selected ready
      (parked_init_read_ne [])
  have hother (i : Fin (k + 2)) (ha : i ≠ advice) (ht : i ≠ target) :
      done.work i = (Tape.init []).move Dir3.right := by
    have hread := parked_init_read_ne (if i = advice then a else [])
    rw [← htrace, TM.pairBuildTM_trace_preserves_other_work advice target i
      steps selected ready ha ht hread]
    simp [ready, warm, parked, ha]
  have hinv := TM.startInvariant_reachesIn last hr
    ((Tape.StartInvariant.init_ofBool x).move Dir3.right)
    (fun i => (Tape.StartInvariant.init_ofBool _).move Dir3.right)
    (Tape.StartInvariant.init_nil.move Dir3.right)
  refine ⟨TM.phase2Wrap first last done, 1 + 1 + steps, by omega, hrun, congrArg Sum.inr hh,
    hpair, hother, hblank, hinv.2.1 advice⟩

end RelativizedClasses
