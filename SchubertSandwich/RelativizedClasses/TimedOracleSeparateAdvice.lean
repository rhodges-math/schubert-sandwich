import SchubertSandwich.RelativizedClasses.AdvisedPairBuild
import SchubertSandwich.RelativizedClasses.TimedOracleSuffixCall

/-! # Reading input and advice from separate tapes -/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

private abbrev adviceIndex (k : ℕ) : Fin (suffixCallCount k 0) := Fin.last (0 + (k + 4) + 1)

private abbrev pairIndex (k : ℕ) : Fin (suffixCallCount k 0) :=
  placeWorkIdx 0 2 (⟨k + 2, by omega⟩ : Fin (k + 4))

private theorem advice_outside_call (k : ℕ) :
    ¬placeWorkInMiddle 0 (k + 4) (post := 2) (adviceIndex k) := by
  intro h
  have hv := h.2
  simp only [adviceIndex, Fin.val_last] at hv
  omega

private theorem advice_ne_pair (k : ℕ) : adviceIndex k ≠ pairIndex k := by
  intro h
  exact advice_outside_call k (h.symm ▸ placeWorkInMiddle_placeWorkIdx 0 2 _)

private abbrev advicePairStage (k : ℕ) :=
  ofPlain (advisedPairBuild (adviceIndex k) (pairIndex k)) (adviceIndex k)

/-- Run a timed machine on the explicit pair of the input and its advice. -/
abbrev onSeparateAdvice {k : ℕ} (M : TimedOracleMachine k) :=
  (advicePairStage k).sequence (M.workCallSuffix 0 (adviceIndex k) (advice_outside_call k)) rfl

/-- Forming the input pair and running its timed oracle computation has linear overhead. -/
theorem onSeparateAdvice_printsWithin {k : ℕ} {M : TimedOracleMachine k} (oracle : Language)
    {x a result : List Bool} {bound : ℕ} (h : M.PrintsWithin oracle (pair x a) [] result bound) :
    M.onSeparateAdvice.PrintsWithin oracle x a result
      (6 * x.length + 3 * a.length + 2 * bound + result.length + 29) := by
  let first := advicePairStage k
  let last := M.workCallSuffix 0 (adviceIndex k) (advice_outside_call k)
  obtain ⟨c, time, ht, hc, hch, hp, hrest, hblank, _⟩ :=
    advisedPairBuild_run (adviceIndex k) (pairIndex k) (advice_ne_pair k) x a
  have hstartW (i : Fin (suffixCallCount k 0)) : ((first.initCfg x a).work i).StartInvariant := by
    change (Tape.init (if i = adviceIndex k then a.map Γ.ofBool else [])).StartInvariant
    split
    · exact Tape.StartInvariant.init_ofBool a
    · exact Tape.StartInvariant.init_nil
  have hinv := TM.startInvariant_reachesIn first.machine hc
    (Tape.StartInvariant.init_ofBool x) hstartW Tape.StartInvariant.init_nil
  let input := transitionInput c.input
  let work := fun i => transitionTape (c.work i)
  have hi : input.StartInvariant := by
    change (transitionInput c.input).StartInvariant
    simpa only [Tape.StartInvariant, transitionInput_cells] using hinv.1
  have hip : Parked input := ⟨transitionInput_head_ge _ hinv.1.1, hi.2⟩
  have hw (i : Fin (suffixCallCount k 0)) : (work i).StartInvariant ∧ 1 ≤ (work i).head := by
    have hs := hinv.2.1 i
    change (transitionTape (c.work i)).StartInvariant ∧ 1 ≤ (transitionTape (c.work i)).head
    exact ⟨by simpa only [Tape.StartInvariant, transitionTape_cells hs] using hs,
      one_le_head_transitionTape _ hs.1⟩
  have hshape (j : Fin (k + 4)) : work (placeWorkIdx 0 2 j) =
      if j.val = k + 2 then (Tape.init ((pair x a).map Γ.ofBool)).move .right else parkedBlank := by
    change transitionTape (c.work (placeWorkIdx 0 2 j)) = _
    by_cases hval : j.val = k + 2
    · have hj : placeWorkIdx 0 2 j = pairIndex k := congrArg (placeWorkIdx 0 2) (Fin.ext hval)
      rw [ite_eq_left hval, hj, hp]
      exact (parked_init_input (pair x a)).transitionTape_eq_self
    · have ha : placeWorkIdx 0 2 j ≠ adviceIndex k := by
        intro he
        exact advice_outside_call k (he ▸ placeWorkInMiddle_placeWorkIdx 0 2 j)
      have hp' : placeWorkIdx 0 2 j ≠ pairIndex k := by
        intro he
        exact hval (congrArg Fin.val (placeWorkIdx_injective 0 2 he))
      rw [ite_eq_right hval, hrest _ ha hp']
      exact (parked_init_input []).transitionTape_eq_self
  obtain ⟨d, td, htd, hd, hdh, hres⟩ := M.workCallSuffix_run 0 (adviceIndex k)
    (advice_outside_call k) oracle input work hi hip hw h hshape
  have hseam : last.sequenceStart first c =
      (⟨last.machine.qstart, input, work, parkedBlank⟩ : Cfg _ last.machine.Q) := by
    refine Cfg.ext rfl rfl rfl ?_
    change transitionTape c.output = parkedBlank
    rw [hblank]
    exact (parked_init_input []).transitionTape_eq_self
  rw [← hseam] at hd
  have hc' : first.ReachesIn oracle time (first.initCfg x a) c :=
    ofPlain_reachesIn first.machine first.adviceTape oracle hc
  have hr := sequence_reachesIn first last rfl oracle hc' hch hd
  have hin : phase1Wrap first.machine last.machine (first.initCfg x a) =
      M.onSeparateAdvice.initCfg x a := rfl
  rw [hin] at hr
  rw [pair_length] at htd
  simp only [pairBuildTime] at ht
  exact ⟨_, by omega, _, hr, (phase2Wrap_halted_iff first.machine last.machine _).mpr hdh, hres⟩

end RelativizedClasses.TimedOracleMachine
