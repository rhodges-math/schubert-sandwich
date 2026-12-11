import SchubertSandwich.RelativizedClasses.FinishWorkWord
import SchubertSandwich.RelativizedClasses.TimedOracleConfinement
import SchubertSandwich.RelativizedClasses.TimedOracleSequence
import SchubertSandwich.RelativizedClasses.TimedOracleSuffix
import SchubertSandwich.RelativizedClasses.TimedOracleWorkCall

/-! # Calling a timed machine on a prepared work word -/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM
open scoped Classical

/-- The work layout for a call with a reserved suffix. -/
abbrev suffixCallCount (k extra : ℕ) := 0 + (k + 4) + (extra + 2)

private abbrev emitSuffix {k : ℕ} (extra : ℕ) (advice : Fin (suffixCallCount k extra)) :=
  ofPlain (finishWorkWord (placeWorkIdx 0 (extra + 2) (Fin.last (k + 3)))) advice

/-- Call a machine on a prepared word and print its result on the real output. -/
abbrev workCallSuffix {k : ℕ} (M : TimedOracleMachine k) (extra : ℕ)
    (advice : Fin (suffixCallCount k extra)) (hAdvice : ¬placeWorkInMiddle 0 (k + 4) advice) :=
  (M.workCall.placeSuffix extra advice hAdvice).sequence (emitSuffix extra advice) rfl

/-- The reserved suffix is kept stable and the running time is linear in the call and its words. -/
theorem workCallSuffix_run {k : ℕ} (M : TimedOracleMachine k) (extra : ℕ)
    (advice : Fin (suffixCallCount k extra)) (hAdvice : ¬placeWorkInMiddle 0 (k + 4) advice)
    (oracle : Language) (input : Tape) (work : Fin (suffixCallCount k extra) → Tape)
    (hi : input.StartInvariant) (hip : Parked input)
    (hw : ∀ i, (work i).StartInvariant ∧ 1 ≤ (work i).head)
    {word result : List Bool} {tg : ℕ} (hg : M.PrintsWithin oracle word [] result tg)
    (hshape : ∀ j : Fin (k + 4), work (placeWorkIdx 0 (extra + 2) j) =
      if j.val = k + 2 then (Tape.init (word.map Γ.ofBool)).move .right else parkedBlank) :
    ∃ c t, t ≤ 2 * tg + word.length + result.length + 14 ∧
      (M.workCallSuffix extra advice hAdvice).ReachesIn oracle t
        ⟨(M.workCallSuffix extra advice hAdvice).machine.qstart, input, work, parkedBlank⟩ c ∧
      (M.workCallSuffix extra advice hAdvice).machine.halted c ∧ c.output.HasOutput result := by
  let call := M.workCall.placeSuffix extra advice hAdvice
  let emit := emitSuffix extra advice
  obtain ⟨time, ht, hg⟩ := hg
  obtain ⟨d, hd, hdh, hdi, hdo, hdr⟩ := M.workCall_run oracle input hip.read_ne_start hg
  let start := placeWorkCfg M.workCall.machine 0 (extra + 2) work (M.workCallEntry input word [])
  let stop := placeWorkCfg M.workCall.machine 0 (extra + 2) work d
  have hmap : call.ReachesIn oracle (time + 1) start stop :=
    M.workCall.placeSuffix_reachesIn_mapped oracle extra advice hAdvice work
      (fun i _ => (hw i).1.2 _ (hw i).2) hd
  have hstart :
      start = (⟨call.machine.qstart, input, work, parkedBlank⟩ : Cfg _ call.machine.Q) := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) rfl
    by_cases hm : placeWorkInMiddle 0 (k + 4) (post := extra + 2) i
    · let j := placeWorkCoord 0 (k + 4) (post := extra + 2) i hm
      have hj := placeWorkIdx_placeWorkCoord (pre := 0) (n := k + 4) (post := extra + 2) i hm
      change start.work i = work i
      rw [← hj]
      change (placeWorkCfg M.workCall.machine 0 (extra + 2) work
        (M.workCallEntry input word [])).work (placeWorkIdx 0 (extra + 2) j) = _
      rw [placeWorkCfg_work_middle, workCallEntry_work, hshape]
      by_cases h : j.val = k + 2
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_self, ite_eq_right h]
        rfl
    · exact placeWorkCfg_work_extra M.workCall.machine 0 (extra + 2) work _ i hm
  have hentrySI (i : Fin (k + 4)) : ((M.workCallEntry input word []).work i).StartInvariant := by
    rw [workCallEntry_work]
    exact (Tape.StartInvariant.init_ofBool _).move _
  have hentryBound (i : Fin (k + 4)) : TapeConfined ((M.workCallEntry input word []).work i)
      (word.length + 1) := by
    rw [workCallEntry_work]
    have hits :
        (if i.val = k + 2 then word else if i.val = M.adviceTape.val then [] else []).length ≤
        word.length := by
      simp only [ite_self]
      split <;> simp
    refine ⟨by change 1 ≤ word.length + 1; omega, fun j hj => ?_⟩
    rw [Tape.move_cells]
    exact (init_confined _).2 j (by omega)
  have hdSI := M.workCall.reachesIn_startInvariant oracle hd hi hentrySI
    (Tape.StartInvariant.init_nil.move .right)
  have hdBound := M.workCall.reachesIn_work_confined oracle hd hentryBound
  let middle := emit.sequenceStart call stop
  have hmi : middle.input = input := by
    change transitionInput d.input = input
    rw [hdi, hip.transitionInput_eq_self]
  have hmo : middle.output = parkedBlank := by
    change transitionTape d.output = parkedBlank
    rw [hdo]
    exact (parked_init_input []).transitionTape_eq_self
  have hmW (i : Fin (suffixCallCount k extra)) : (middle.work i).StartInvariant := by
    change (transitionTape (stop.work i)).StartInvariant
    by_cases hm : placeWorkInMiddle 0 (k + 4) (post := extra + 2) i
    · let j := placeWorkCoord 0 (k + 4) (post := extra + 2) i hm
      have hj := placeWorkIdx_placeWorkCoord (pre := 0) (n := k + 4) (post := extra + 2) i hm
      rw [← hj]
      change (transitionTape ((placeWorkCfg M.workCall.machine 0 (extra + 2) work d).work
        (placeWorkIdx 0 (extra + 2) j))).StartInvariant
      rw [placeWorkCfg_work_middle]
      exact (transitionTape_confined (hdSI.2.1 j) (hdBound j)).1
    · change
        (transitionTape
          ((placeWorkCfg M.workCall.machine 0 (extra + 2) work d).work i)).StartInvariant
      rw [placeWorkCfg_work_extra _ _ _ _ _ _ hm, transitionTape_eq_self ((hw i).1.2 _ (hw i).2)]
      exact (hw i).1
  let j : Fin (k + 4) := Fin.last (k + 3)
  let idx := placeWorkIdx 0 (extra + 2) j
  have hmr : middle.work idx = transitionTape (d.work j) :=
    congrArg transitionTape (placeWorkCfg_work_middle M.workCall.machine 0 (extra + 2) work d j)
  have hres : (middle.work idx).HasOutput result := by
    rw [hmr]
    exact (Tape.hasOutput_congr (transitionTape_cells (hdSI.2.1 j)) _).mpr hdr
  have hbound : (middle.work idx).head ≤ word.length + time + 3 := by
    rw [hmr]
    exact (transitionTape_confined (hdSI.2.1 j) (hdBound j)).2.1.trans (by omega)
  obtain ⟨e, te, hte, he, heh, her⟩ := finishWorkWord_hoareTime idx result (word.length + time + 3)
    middle.input middle.work middle.output ⟨hmi.symm ▸ hi, hmW, hmo, hres, hbound⟩
  have he' := ofPlain_reachesIn emit.machine emit.adviceTape oracle he
  rw [hstart] at hmap
  have hr := sequence_reachesIn call emit rfl oracle hmap hdh he'
  have hmax : max (word.length + time + 3) 1 = word.length + time + 3 := max_eq_left (by omega)
  rw [hmax] at hte
  exact ⟨_, _, by omega, hr, (phase2Wrap_halted_iff call.machine emit.machine _).mpr heh, her⟩

end RelativizedClasses.TimedOracleMachine
