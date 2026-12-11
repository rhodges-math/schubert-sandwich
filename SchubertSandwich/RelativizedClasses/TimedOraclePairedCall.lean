import SchubertSandwich.RelativizedClasses.PreparePairedWork
import SchubertSandwich.RelativizedClasses.FinishWorkWord
import SchubertSandwich.RelativizedClasses.TimedOracleWorkCall
import SchubertSandwich.RelativizedClasses.TimedOracleConfinement
import SchubertSandwich.RelativizedClasses.TimedOracleSequence

/-! # A timed oracle call on one paired word -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

private abbrev callInputIndex (k : ℕ) : Fin (k + 2 + 2) :=
  (Fin.last (k + 2)).castSucc

private abbrev prepareCall {k : ℕ} (M : TimedOracleMachine k) :=
  ofPlain (preparePairedWork (callInputIndex k) M.workCall.adviceTape) M.workCall.adviceTape

private abbrev callFinish {k : ℕ} (M : TimedOracleMachine k) :=
  ofPlain (finishWorkWord (Fin.last (k + 3))) M.workCall.adviceTape

/-- Accept a paired input containing the argument and advice for an arbitrary oracle machine. -/
abbrev callOnPair {k : ℕ} (M : TimedOracleMachine k) :=
  ((prepareCall M).sequence M.workCall rfl).sequence (callFinish M) rfl

private theorem callPair_indices {k : ℕ} (M : TimedOracleMachine k) :
    callInputIndex k ≠ M.workCall.adviceTape := by
  intro he
  have h := congrArg Fin.val he
  change k + 2 = M.adviceTape.val at h
  have ha := M.adviceTape.isLt
  omega

private theorem prepareCall_step {k : ℕ} (M : TimedOracleMachine k)
    (x advice : List Bool) (p : Cfg (k + 2 + 2) (prepareCall M).machine.Q)
    (hi : Parked p.input) (ho : p.output = parkedBlank)
    (hx : p.work (callInputIndex k) = (Tape.init (x.map Γ.ofBool)).move Dir3.right)
    (ha : p.work M.workCall.adviceTape = (Tape.init (advice.map Γ.ofBool)).move Dir3.right)
    (hb : ∀ i, i ≠ callInputIndex k → i ≠ M.workCall.adviceTape → p.work i = parkedBlank) :
    M.workCall.sequenceStart (prepareCall M) p = M.workCallEntry p.input x advice := by
  refine Cfg.ext rfl (TM.transitionInput_eq_self hi.read_ne_start) ?_ ?_
  · funext i
    change TM.transitionTape (p.work i) = (M.workCallEntry p.input x advice).work i
    rw [M.workCallEntry_work]
    by_cases hl : i.val = k + 2
    · have eq : i = callInputIndex k := Fin.ext hl
      rw [ite_eq_left hl, eq, hx]
      exact transitionTape_eq_self (t := (Tape.init (x.map Γ.ofBool)).move Dir3.right)
        (parked_init_input x).read_ne_start
    · rw [ite_eq_right hl]
      by_cases hr : i.val = M.adviceTape.val
      · have eq : i = M.workCall.adviceTape := Fin.ext hr
        rw [ite_eq_left hr, eq, ha]
        exact transitionTape_eq_self (t := (Tape.init (advice.map Γ.ofBool)).move Dir3.right)
          (parked_init_input advice).read_ne_start
      · rw [ite_eq_right hr, hb i
          (fun he => hl (congrArg Fin.val he))
          (fun he => hr (congrArg Fin.val he)),
          transitionTape_eq_self (t := parkedBlank) (parked_init_input []).read_ne_start]
        rfl
  · change TM.transitionTape p.output = parkedBlank
    rw [ho, transitionTape_eq_self (t := parkedBlank) (parked_init_input []).read_ne_start]

private theorem prepared_tape_bounded (bits : List Bool) {B : ℕ}
    (hB : max bits.length 1 ≤ B) :
    TapeConfined ((Tape.init (bits.map Γ.ofBool)).move Dir3.right) B :=
  ⟨(le_max_right _ _).trans hB, fun i hi => (init_confined bits).2 i
    (((le_max_left _ _).trans hB).trans_lt hi)⟩

/-- The common prefix prepares both words and invokes the oracle computation. -/
abbrev pairedWorkPrefix {k : ℕ} (M : TimedOracleMachine k) :=
  (prepareCall M).sequence M.workCall rfl

/-- The paired call preserves the original input cells and leaves a bounded
work bank containing the delimited result. -/
theorem pairedWorkPrefix_run {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    {x advice y : List Bool} {time : ℕ} (h : M.PrintsAt oracle x advice y time) :
    ∃ d s, s ≤ 4 * x.length + 3 * advice.length + time + 18 ∧
      M.pairedWorkPrefix.ReachesIn oracle s (M.pairedWorkPrefix.initCfg (pair x advice) []) d ∧
      M.pairedWorkPrefix.machine.halted d ∧ Parked d.input ∧ d.input.StartInvariant ∧
      d.input.head ≤ 4 * x.length + 3 * advice.length + 16 ∧
      d.input.cells = (Tape.init ((pair x advice).map Γ.ofBool)).cells ∧
      d.output = parkedBlank ∧
      (∀ i, (d.work i).StartInvariant ∧ TapeConfined (d.work i)
        (x.length + advice.length + time + 2)) ∧
      (d.work (Fin.last (k + 3))).HasOutput y := by
  let pre := prepareCall M
  let prepRun := pre.sequence M.workCall rfl
  obtain ⟨p, t, ht, hp, hh, hip, his, hop, hxp, hap, hbp⟩ :=
    preparePairedWork_run (callInputIndex k) M.workCall.adviceTape (callPair_indices M) x advice
  have hentry := prepareCall_step M x advice p hip hop hxp hap hbp
  obtain ⟨d, hd, hdhalt, hdi, hdo, hdr⟩ := M.workCall_run oracle p.input hip.read_ne_start h
  have hpre : pre.ReachesIn oracle t (pre.initCfg (pair x advice) []) p := by
    have hinit : pre.initCfg (pair x advice) [] = pre.machine.initCfg (pair x advice) := by
      refine Cfg.ext rfl rfl ?_ rfl
      funext i
      simp only [initCfg, List.map_nil, ite_self]
    rw [hinit]
    exact ofPlain_reachesIn _ _ oracle hp
  have hrun := sequence_reachesIn pre M.workCall rfl oracle hpre hh (hentry.symm ▸ hd)
  let d' := phase2Wrap pre.machine M.workCall.machine d
  let B := x.length + advice.length + 1
  have hwork (i : Fin (k + 2 + 2)) :
      ((M.workCallEntry p.input x advice).work i).StartInvariant ∧
      TapeConfined ((M.workCallEntry p.input x advice).work i) B := by
    rw [M.workCallEntry_work]
    have hx : max x.length 1 ≤ B := by unfold B; omega
    have ha : max advice.length 1 ≤ B := by unfold B; omega
    have hn : max ([] : List Bool).length 1 ≤ B := by simp [B]
    split
    · exact ⟨(Tape.StartInvariant.init_ofBool x).move _, prepared_tape_bounded x hx⟩
    · split
      · exact ⟨(Tape.StartInvariant.init_ofBool advice).move _, prepared_tape_bounded advice ha⟩
      · exact ⟨Tape.StartInvariant.init_nil.move _, prepared_tape_bounded [] hn⟩
  have hSI := M.workCall.reachesIn_startInvariant oracle hd his (fun i => (hwork i).1)
    (Tape.StartInvariant.init_nil.move Dir3.right)
  have hbound := M.workCall.reachesIn_work_confined oracle hd (fun i => (hwork i).2)
  have hihead := (TM.head_le_start_add_of_reachesIn _ hp).1
  have hinputhead : p.input.head ≤ 4 * x.length + 3 * advice.length + 16 := by
    exact hihead.trans (by change 0 + t ≤ _; omega)
  have hicells := TM.reachesIn_input_cells _ hp
  have hwork' (i : Fin (k + 2 + 2)) :
      (d.work i).StartInvariant ∧ TapeConfined (d.work i) (x.length + advice.length + time + 2) :=
    ⟨hSI.2.1 i, (hbound i).mono (by unfold B; omega)⟩
  refine ⟨d', t + 1 + (time + 1), by omega, hrun, congrArg Sum.inr hdhalt, ?_,
    ?_, ?_, ?_, hdo, hwork', hdr⟩
  · change Parked d.input
    rwa [hdi]
  · change d.input.StartInvariant
    rwa [hdi]
  · change d.input.head ≤ _
    rwa [hdi]
  · change d.input.cells = _
    rw [hdi]
    exact hicells

/-- Pair parsing and tape redirection add only a linear amount of time. -/
theorem callOnPair_printsWithin {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    {x advice y : List Bool} {time : ℕ} (h : M.PrintsAt oracle x advice y time) :
    M.callOnPair.PrintsWithin oracle (pair x advice) [] y
      (5 * x.length + 4 * advice.length + 2 * time + y.length + 32) := by
  obtain ⟨d, s, hs, hd, hh, hi, hsi, _, _, ho, hw, hr⟩ := M.pairedWorkPrefix_run oracle h
  let last := callFinish M
  let c := last.sequenceStart M.pairedWorkPrefix d
  let B := x.length + advice.length + time + 2
  have hwork (i : Fin (k + 2 + 2)) : (c.work i).StartInvariant ∧ TapeConfined (c.work i) (B + 1) :=
    transitionTape_confined (hw i).1 (hw i).2
  have hic : c.input.StartInvariant := by
    change (TM.transitionInput d.input).StartInvariant
    rw [TM.transitionInput_eq_self hi.read_ne_start]
    exact hsi
  have hoc : c.output = parkedBlank := by
    change TM.transitionTape d.output = _
    rw [ho]
    exact transitionTape_eq_self (t := parkedBlank) (parked_init_input []).read_ne_start
  have hrc : (c.work (Fin.last (k + 3))).HasOutput y := by
    change (TM.transitionTape (d.work (Fin.last (k + 3)))).HasOutput y
    exact (Tape.hasOutput_congr (transitionTape_cells (hw _).1) _).mpr hr
  obtain ⟨e, t, ht, he, hhalt, heout⟩ :=
    finishWorkWord_hoareTime (Fin.last (k + 3)) y (B + 1) c.input c.work c.output
      ⟨hic, fun i => (hwork i).1, hoc, hrc, (hwork _).2.1⟩
  have he' : last.ReachesIn oracle t c e := ofPlain_reachesIn _ _ oracle he
  have hrun := sequence_reachesIn M.pairedWorkPrefix last rfl oracle hd hh he'
  refine ⟨s + 1 + t, ?_, phase2Wrap M.pairedWorkPrefix.machine last.machine e, hrun,
    congrArg Sum.inr hhalt, heout⟩
  have hb : max (B + 1) 1 = B + 1 := max_eq_left (by omega)
  rw [hb] at ht
  unfold B at ht
  omega

end RelativizedClasses.TimedOracleMachine
