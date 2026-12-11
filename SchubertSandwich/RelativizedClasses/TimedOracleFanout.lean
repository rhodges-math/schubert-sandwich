import SchubertSandwich.RelativizedClasses.TimedOraclePairedCall
import SchubertSandwich.RelativizedClasses.PairWorkWithInput

/-! # Retaining the input alongside a timed oracle result -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

private abbrev pairCallExit {k : ℕ} (M : TimedOracleMachine k) :=
  ofPlain (pairWorkWithInputTM (Fin.last (k + 3))) M.pairedWorkPrefix.adviceTape

/-- On the paired input, return both the oracle result and the original pair. -/
abbrev pairedCallWithInputTM {k : ℕ} (M : TimedOracleMachine k) :=
  M.pairedWorkPrefix.sequence (pairCallExit M) rfl

private theorem transitionTape_parked {t : Tape} (h : t.StartInvariant) :
    Parked (transitionTape t) := by
  have he := transitionTape_cells h
  refine ⟨?_, fun i hi => (congrFun he i).trans_ne (h.2 i hi)⟩
  by_cases hh : t.head = 0
  · have hr : t.read = Γ.start := by
      change t.cells t.head = Γ.start
      rw [hh]
      exact h.1
    unfold transitionTape
    rw [TM.idleDir_right_of_start hr, TM.writeAndMove_readBack_of_startInvariant _ h]
    change 1 ≤ t.head + 1
    omega
  · have hp : 1 ≤ t.head := by omega
    rw [transitionTape_eq_self (h.read_ne_start hp)]
    exact hp

/-- The work-tape oracle invocation retains its input with linear time overhead. -/
theorem pairedCallWithInputTM_printsWithin {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    {x advice y : List Bool} {time : ℕ} (h : M.PrintsAt oracle x advice y time) :
    M.pairedCallWithInputTM.PrintsWithin oracle (pair x advice) [] (pair y (pair x advice))
      (24 * (x.length + advice.length + time + y.length + 1) + 60) := by
  let first := M.pairedWorkPrefix
  let last := pairCallExit M
  let source := Fin.last (k + 3)
  obtain ⟨d, s, hs, hd, hh, hi, his, hib, hic, ho, hw, hy⟩ := M.pairedWorkPrefix_run oracle h
  let c := last.sequenceStart first d
  let B := 4 * x.length + 3 * advice.length + time + 17
  have hsame : c.input = d.input := transitionInput_eq_self hi.read_ne_start
  have hwork (i : Fin (k + 2 + 2)) : Parked (c.work i) ∧ (c.work i).StartInvariant ∧
      TapeConfined (c.work i) B := by
    obtain ⟨hinv, hb⟩ := transitionTape_confined (hw i).1 (hw i).2
    exact ⟨transitionTape_parked (hw i).1, hinv, hb.mono (by unfold B; omega)⟩
  have hcy : (c.work source).HasOutput y := by
    change (transitionTape (d.work source)).HasOutput y
    exact (Tape.hasOutput_congr (transitionTape_cells (hw source).1) _).mpr hy
  have hco : c.output = parkedBlank := by
    change transitionTape d.output = parkedBlank
    rw [ho]
    exact transitionTape_eq_self (t := parkedBlank) (parked_init_input []).read_ne_start
  obtain ⟨e, t, ht, he, hhalt, heOut⟩ := pairWorkWithInputTM_hoareTime source y (pair x advice) B
    c.input c.work c.output ⟨hsame.symm ▸ hi, hsame.symm ▸ his,
      by rw [hsame]; unfold B; omega, hsame.symm ▸ hic, fun i => ⟨(hwork i).1, (hwork i).2.1⟩,
      hcy, (hwork source).2.2.1, hco⟩
  have he' : last.ReachesIn oracle t c e := ofPlain_reachesIn _ _ oracle he
  have hrun := sequence_reachesIn first last rfl oracle hd hh he'
  refine ⟨s + 1 + t, ?_, phase2Wrap first.machine last.machine e, hrun,
    congrArg Sum.inr hhalt, heOut⟩
  unfold B pairInputWorkTime at ht
  rw [pair_length] at ht
  omega

end RelativizedClasses.TimedOracleMachine
