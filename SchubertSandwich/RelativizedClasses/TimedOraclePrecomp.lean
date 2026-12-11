import SchubertSandwich.RelativizedClasses.FinishWorkWord
import SchubertSandwich.RelativizedClasses.TimedOracleConfinement
import SchubertSandwich.RelativizedClasses.TimedOraclePlacement
import SchubertSandwich.RelativizedClasses.TimedOracleSequence
import SchubertSandwich.RelativizedClasses.TimedOracleWorkCall
import Complexitylib.Models.TuringMachine.Composition.Internal.FirstPhase
import SchubertSandwich.RelativizedClasses.WorkWordPreparation

/-! # Preparing the input of a timed oracle computation -/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM
open scoped Classical

private theorem blank_parked : Parked parkedBlank := parked_init_input []

private abbrev precompTapeCount (ka kb : ℕ) := compositionTapeCount ka (kb + 3)

private abbrev preparedIndex (ka kb : ℕ) : Fin (precompTapeCount ka kb) :=
  compositionSecondWorkIdx ka (kb + 3) ⟨kb + 2, by omega⟩

private abbrev precompCall {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) :=
  body.workCall.placePrefix (0 + (ka + 1))

private abbrev precompResult (ka kb : ℕ) : Fin (precompTapeCount ka kb) :=
  placeWorkIdx (0 + (ka + 1)) 0 (Fin.last (kb + 3))

private abbrev precompEmit {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) :=
  ofPlain (finishWorkWord (precompResult ka kb)) (precompCall ka body).adviceTape

private abbrev precompTail {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) :=
  (precompCall ka body).sequence (precompEmit ka body) rfl

private abbrev precompPrepare {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) :=
  ofPlain (prepareWorkWord (compositionRawOutputIdx ka (kb + 3)) (preparedIndex ka kb))
    (precompCall ka body).adviceTape

private abbrev precompHead {ka kb : ℕ} (ordinary : TM ka) (body : TimedOracleMachine kb) :=
  ofPlain (compositionFirstTM ordinary (kb + 3)) (precompCall ka body).adviceTape

/-- Run an ordinary input computation and then an oracle program with empty advice. -/
abbrev precomposePlain {ka kb : ℕ} (ordinary : TM ka) (body : TimedOracleMachine kb) :=
  (precompHead ordinary body).sequence
    ((precompPrepare ka body).sequence (precompTail ka body) rfl) rfl

private theorem placedIndex_lt_or_last {ka kb : ℕ} (i : Fin (precompTapeCount ka kb))
    (hm : placeWorkInMiddle (0 + (ka + 1)) (kb + 4) (post := 0) i) :
    ∃ j : Fin (kb + 4), i = placeWorkIdx (0 + (ka + 1)) 0 j :=
  ⟨placeWorkCoord (0 + (ka + 1)) (kb + 4) (post := 0) i hm,
    (placeWorkIdx_placeWorkCoord (pre := 0 + (ka + 1)) (n := kb + 4) (post := 0) i hm).symm⟩

private theorem precompTail_run {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb)
    (oracle : Language) (input : Tape) (work : Fin (precompTapeCount ka kb) → Tape)
    (hi : input.StartInvariant) (hip : Parked input)
    (hw : ∀ i, (work i).StartInvariant ∧ 1 ≤ (work i).head)
    {word result : List Bool} {time : ℕ} (hprint : body.PrintsAt oracle word [] result time)
    (hplaced : ∀ i : Fin (kb + 4), work (placeWorkIdx (0 + (ka + 1)) 0 i) =
      (body.workCallEntry input word []).work i) :
    ∃ c t, t ≤ 2 * time + word.length + result.length + 14 ∧
      (precompTail ka body).ReachesIn oracle t
        ⟨(precompTail ka body).machine.qstart, input, work, parkedBlank⟩ c ∧
      (precompTail ka body).machine.halted c ∧ c.output.HasOutput result := by
  let call := precompCall ka body
  let emit := precompEmit ka body
  obtain ⟨d, hd, hhalt, hin, hout, hres⟩ := body.workCall_run oracle input hip.read_ne_start hprint
  have hframe (i : Fin (precompTapeCount ka kb)) : (work i).read ≠ Γ.start :=
    (hw i).1.2 _ (hw i).2
  have hmap := body.workCall.placePrefix_reachesIn_mapped oracle (0 + (ka + 1)) work
    (fun i _ => hframe i) hd
  let start := placeWorkCfg body.workCall.machine (0 + (ka + 1)) 0 work
    (body.workCallEntry input word [])
  let stop := placeWorkCfg body.workCall.machine (0 + (ka + 1)) 0 work d
  change call.ReachesIn oracle (time + 1) start stop at hmap
  have hstart :
      start = (⟨call.machine.qstart, input, work, parkedBlank⟩ : Cfg _ call.machine.Q) := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) rfl
    by_cases hm : placeWorkInMiddle (0 + (ka + 1)) (kb + 4) (post := 0) i
    · obtain ⟨j, rfl⟩ := placedIndex_lt_or_last i hm
      exact (placeWorkCfg_work_middle body.workCall.machine (0 + (ka + 1)) 0 work _ j).trans
        (hplaced j).symm
    · exact placeWorkCfg_work_extra body.workCall.machine (0 + (ka + 1)) 0 work _ i hm
  have hstartSI (i : Fin (kb + 4)) :
      ((body.workCallEntry input word []).work i).StartInvariant := by
    rw [workCallEntry_work]
    exact (Tape.StartInvariant.init_ofBool _).move _
  have hstartBound (i : Fin (kb + 4)) : TapeConfined ((body.workCallEntry input word []).work i)
      (word.length + 1) := by
    rw [workCallEntry_work]
    split
    · refine ⟨by change 1 ≤ word.length + 1; omega, fun j hj => ?_⟩
      rw [Tape.move_cells]
      exact (init_confined word).2 j (by omega)
    · simp only [ite_self, List.map_nil]
      refine ⟨Nat.le_add_left 1 word.length, fun j hj => ?_⟩
      rw [Tape.move_cells]
      exact (init_confined []).2 j (by simpa using Nat.zero_lt_of_lt hj)
  have hSI := body.workCall.reachesIn_startInvariant oracle hd hi hstartSI
    (Tape.StartInvariant.init_nil.move .right)
  have hlocal := body.workCall.reachesIn_work_confined oracle hd hstartBound
  let middle := emit.sequenceStart call stop
  have hmiddleInput : middle.input = input := by
    change transitionInput d.input = _
    rw [hin, hip.transitionInput_eq_self]
  have hmiddleOutput : middle.output = parkedBlank := by
    change transitionTape d.output = _
    rw [hout]
    exact blank_parked.transitionTape_eq_self
  have hmiddleWork (i : Fin (precompTapeCount ka kb)) : (middle.work i).StartInvariant := by
    change (transitionTape (stop.work i)).StartInvariant
    by_cases hm : placeWorkInMiddle (0 + (ka + 1)) (kb + 4) (post := 0) i
    · obtain ⟨j, rfl⟩ := placedIndex_lt_or_last i hm
      rw [placeWorkCfg_work_middle]
      exact (transitionTape_confined (hSI.2.1 j) (hlocal j)).1
    · rw [placeWorkCfg_work_extra _ _ _ _ _ _ hm, transitionTape_eq_self (hframe i)]
      exact (hw i).1
  let j : Fin (kb + 4) := Fin.last (kb + 3)
  have hmiddleResult : (middle.work (precompResult ka kb)).HasOutput result := by
    change (transitionTape (stop.work (placeWorkIdx (0 + (ka + 1)) 0 j))).HasOutput result
    rw [placeWorkCfg_work_middle]
    exact (Tape.hasOutput_congr (transitionTape_cells (hSI.2.1 j)) _).mpr hres
  have hmiddleBound : (middle.work (precompResult ka kb)).head ≤ word.length + time + 3 := by
    change (transitionTape (stop.work (placeWorkIdx (0 + (ka + 1)) 0 j))).head ≤ _
    rw [placeWorkCfg_work_middle]
    exact (transitionTape_confined (hSI.2.1 j) (hlocal j)).2.1.trans (by omega)
  obtain ⟨c, t, ht, hc, hch, hap⟩ := finishWorkWord_hoareTime (precompResult ka kb) result
    (word.length + time + 3) middle.input middle.work middle.output
      ⟨hmiddleInput.symm ▸ hi, hmiddleWork, hmiddleOutput, hmiddleResult, hmiddleBound⟩
  have hlast := ofPlain_reachesIn emit.machine emit.adviceTape oracle hc
  have hrun := sequence_reachesIn call emit rfl oracle hmap hhalt hlast
  rw [hstart] at hrun
  refine ⟨_, _, ?_, hrun, (phase2Wrap_halted_iff _ _ _).mpr hch, hap⟩
  have hmax : max (word.length + time + 3) 1 = word.length + time + 3 := max_eq_left (by omega)
  rw [hmax] at ht
  omega

/-- The time for the oracle stage depends on the prepared word's length. -/
theorem precomposePlain_printsWithin {ka kb : ℕ} {ordinary : TM ka} {body : TimedOracleMachine kb}
    (oracle : Language) {f : List Bool → List Bool} {clock : ℕ → ℕ}
    (hf : ordinary.ComputesInTime f clock) (raw : List Bool) {result : List Bool} {tg : ℕ}
    (hg : body.PrintsWithin oracle (f raw) [] result tg) :
    (precomposePlain ordinary body).PrintsWithin oracle raw [] result
      (2 * clock raw.length + 3 * (f raw).length + 2 * tg + result.length + 29) := by
  let head := precompHead ordinary body
  let prep := precompPrepare ka body
  let tail := precompTail ka body
  let last := prep.sequence tail rfl
  let src := compositionRawOutputIdx ka (kb + 3)
  let dst := preparedIndex ka kb
  obtain ⟨a, ta, hta, ha, hha, haWord, haBound, haLast, haMiddle,
      haInput, haHead, haWork, haOutput⟩ :=
    compositionFirstTM_boundary_internal ordinary (kb + 3) hf raw
  let inp := transitionInput a.input
  let work := fun i => transitionTape (a.work i)
  have hip : Parked inp := ⟨haHead, haInput.2⟩
  have hne : src ≠ dst := by
    intro he
    have hv := congrArg Fin.val he
    simp only [src, dst, compositionRawOutputIdx_val, compositionSecondWorkIdx_val] at hv
    omega
  obtain ⟨b, tb, htb, hb, hhb, hbi, hbo, hbw, hbf, hbSI⟩ :=
    prepareWorkWord_run src dst hne inp work (f raw) (ta + 1) hip haWork haWord haBound (haMiddle _)
  have hbStart : prep.sequenceStart head a =
      (⟨prep.machine.qstart, inp, work, parkedBlank⟩ : Cfg _ prep.machine.Q) :=
    Cfg.ext rfl rfl rfl haOutput
  have hb' := ofPlain_reachesIn prep.machine prep.adviceTape oracle hb
  rw [← hbStart] at hb'
  have hplaced (i : Fin (kb + 4)) :
      b.work (placeWorkIdx (0 + (ka + 1)) 0 i) =
        (body.workCallEntry b.input (f raw) []).work i := by
    rw [workCallEntry_work]
    by_cases hx : i.val = kb + 2
    · rw [ite_eq_left hx]
      have he : placeWorkIdx (0 + (ka + 1)) 0 i = dst := by
        apply Fin.ext
        simp only [placeWorkIdx_val, dst, compositionSecondWorkIdx_val]
        omega
      rw [he, hbw]
    rw [ite_eq_right hx, ite_self]
    have hsrc : placeWorkIdx (0 + (ka + 1)) 0 i ≠ src := by
      intro he
      have hv := congrArg Fin.val he
      simp only [placeWorkIdx_val, src, compositionRawOutputIdx_val] at hv
      omega
    have hdst : placeWorkIdx (0 + (ka + 1)) 0 i ≠ dst := by
      intro he
      have hv := congrArg Fin.val he
      simp only [placeWorkIdx_val, dst, compositionSecondWorkIdx_val] at hv
      exact hx (by omega)
    rw [hbf _ hsrc hdst]
    by_cases h : i.val < kb + 3
    · exact haMiddle ⟨i.val, h⟩
    have hlast : placeWorkIdx (0 + (ka + 1)) 0 i = compositionVirtualInputIdx ka (kb + 3) := by
      apply Fin.ext
      simp only [placeWorkIdx_val, compositionVirtualInputIdx_val]
      have := i.isLt
      omega
    rw [hlast]
    exact haLast
  have hbp : Parked b.input := hbi.symm ▸ hip
  have htailStart : tail.sequenceStart prep b =
      (⟨tail.machine.qstart, b.input, b.work, parkedBlank⟩ : Cfg _ tail.machine.Q) := by
    refine Cfg.ext rfl hbp.transitionInput_eq_self (funext fun i => ?_) ?_
    · exact transitionTape_eq_self ((hbSI i).1.2 _ (hbSI i).2)
    · change transitionTape b.output = parkedBlank
      rw [hbo]
      exact blank_parked.transitionTape_eq_self
  obtain ⟨time, ht, hg⟩ := hg
  obtain ⟨c, tc, htc, hc, hhc, hap⟩ := precompTail_run ka body oracle b.input b.work
    (hbi.symm ▸ haInput) hbp hbSI hg hplaced
  rw [← htailStart] at hc
  have hsecond := sequence_reachesIn prep tail rfl oracle hb' hhb hc
  have hseam : last.sequenceStart head a =
      phase1Wrap prep.machine tail.machine (prep.sequenceStart head a) := rfl
  rw [← hseam] at hsecond
  have ha' := ofPlain_reachesIn head.machine head.adviceTape oracle ha
  change head.ReachesIn oracle ta (head.machine.initCfg raw) a at ha'
  have hrun := sequence_reachesIn head last rfl oracle ha' hha hsecond
  have hinit : phase1Wrap head.machine last.machine (head.machine.initCfg raw) =
      (precomposePlain ordinary body).initCfg raw [] := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) rfl
    change Tape.init [] =
      Tape.init (if i = (precomposePlain ordinary body).adviceTape then [] else [])
    rw [ite_self]
  rw [hinit] at hrun
  have hhalt := (phase2Wrap_halted_iff head.machine last.machine _).mpr
    ((phase2Wrap_halted_iff prep.machine tail.machine _).mpr hhc)
  exact ⟨_, by omega, _, hrun, hhalt, hap⟩

end RelativizedClasses.TimedOracleMachine
