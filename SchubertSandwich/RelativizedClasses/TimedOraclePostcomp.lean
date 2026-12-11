import SchubertSandwich.RelativizedClasses.TimedOracleConfinement
import SchubertSandwich.RelativizedClasses.TimedOraclePlacement
import SchubertSandwich.RelativizedClasses.TimedOracleSequence
import SchubertSandwich.RelativizedClasses.TimedOracleSuffixCall
import SchubertSandwich.RelativizedClasses.TimedOracleWorkOutput
import SchubertSandwich.RelativizedClasses.WorkWordPreparation
import Complexitylib.Models.TuringMachine.Combinators.RetargetCompute

/-! # Ordinary processing after a timed oracle computation -/

noncomputable section
namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM
open scoped Classical

private abbrev postCount (ka kb : ℕ) := (0 + (ka + 1)) + (kb + 3)

private abbrev postFirst {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) :=
  body.onWorkOutput.placePrefix (0 + (ka + 1))

private def spare (parked : Bool) : Tape := if parked then parkedBlank else Tape.init []

private abbrev postStage {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb)
    (parked : Bool) (c : Cfg (kb + 2) body.machine.Q) :
    Cfg (postCount ka kb) (postFirst ka body).machine.Q :=
  { placeWorkCfg body.machine.retargetOutput (0 + (ka + 1)) 0 (fun _ => spare parked)
      (body.machine.retargetCfg c) with output := spare parked }

private theorem spare_transition (parked : Bool) : transitionTape (spare parked) = parkedBlank := by
  cases parked
  · rfl
  · exact (parked_init_input []).transitionTape_eq_self

private theorem postStage_step {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb)
    (oracle : Language) {c d : Cfg (kb + 2) body.machine.Q} (parked : Bool)
    (h : body.step oracle c = some d) :
    ∃ next, (postFirst ka body).step oracle (postStage ka body parked c) =
      some (postStage ka body next d) := by
  have hh : c.state ≠ body.machine.qhalt := by
    intro he
    rw [body.step_of_halted oracle he] at h
    contradiction
  cases hq : body.queryAt c.state with
  | none =>
    refine ⟨true, ((postFirst ka body).step_of_no_query oracle ?_).trans ?_⟩
    · change ((body.queryAt c.state).map fun call => (call.1.castSucc, call.2)).map
        (fun call => (placeWorkIdx (0 + (ka + 1)) 0 call.1, call.2)) = none
      simp only [hq, Option.map_none]
    have hb := (body.step_of_no_query oracle hq).symm.trans h
    have hretarget := retargetOutput_step_retargetCfg body.machine c
    rw [hb, Option.map_some] at hretarget
    have hp := placeWorkTM_step_placeWorkCfg body.machine.retargetOutput (0 + (ka + 1)) 0
      (fun _ => spare parked) (body.machine.retargetCfg c)
    rw [hretarget] at hp
    have hframe : placeWorkFrameStep (pre := 0 + (ka + 1)) (n := kb + 3) (post := 0)
        (fun _ => spare parked) = fun _ => spare true := by
      funext i
      exact spare_transition parked
    erw [hframe] at hp
    have hn : (postStage ka body parked c).state ≠ (postFirst ka body).machine.qhalt := hh
    simp only [TM.step, show (placeWorkCfg body.machine.retargetOutput (0 + (ka + 1)) 0
      (fun _ => spare parked) (body.machine.retargetCfg c)).state ≠
        (postFirst ka body).machine.qhalt from hh, ↓reduceIte] at hp
    have hp' := Option.some.inj hp
    have hstate := congrArg Cfg.state hp'
    have hinput := congrArg Cfg.input hp'
    have hwork := congrArg Cfg.work hp'
    simp only [TM.step, hn, ↓reduceIte, Option.some.injEq]
    refine Cfg.ext hstate hinput hwork ?_
    exact spare_transition parked
  | some call =>
    obtain ⟨tape, answer⟩ := call
    have he := Option.some.inj (h.symm.trans (body.step_of_query_instruction oracle hh hq))
    rw [he]
    refine ⟨parked, ?_⟩
    have hq' : (postFirst ka body).queryAt (postStage ka body parked c).state =
        some (placeWorkIdx (0 + (ka + 1)) 0 tape.castSucc, answer) := by
      change ((body.queryAt c.state).map fun call => (call.1.castSucc, call.2)).map
        (fun call => (placeWorkIdx (0 + (ka + 1)) 0 call.1, call.2)) = _
      simp only [hq, Option.map_some]
    have hstep := (postFirst ka body).step_of_query_instruction oracle
      (c := postStage ka body parked c) hh hq'
    have hwork : (postStage ka body parked c).work
        (placeWorkIdx (0 + (ka + 1)) 0 tape.castSucc) = c.work tape := by
      exact (placeWorkCfg_work_middle body.machine.retargetOutput (0 + (ka + 1)) 0
        (fun _ => spare parked) (body.machine.retargetCfg c) tape.castSucc).trans
        (retargetCfg_work_lt body.machine c _ tape.isLt)
    rw [hwork] at hstep
    exact hstep

private theorem postStage_reachesIn {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb)
    (oracle : Language) {c d : Cfg (kb + 2) body.machine.Q} {t : ℕ}
    (h : body.ReachesIn oracle t c d) (parked : Bool) :
    ∃ next, (postFirst ka body).ReachesIn oracle t
      (postStage ka body parked c) (postStage ka body next d) := by
  induction h generalizing parked with
  | zero => exact ⟨parked, .zero⟩
  | succ hs _ ih =>
    obtain ⟨middle, hm⟩ := postStage_step ka body oracle parked hs
    obtain ⟨next, hn⟩ := ih middle
    exact ⟨next, .succ hm hn⟩

private theorem postStage_init {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) (raw : List Bool) :
    postStage ka body false (body.initCfg raw []) = (postFirst ka body).machine.initCfg raw := by
  refine Cfg.ext rfl rfl (funext fun i => ?_) rfl
  change (placeWorkCfg body.machine.retargetOutput (0 + (ka + 1)) 0 (fun _ => spare false)
    (body.machine.retargetCfg (body.initCfg raw []))).work i = Tape.init []
  unfold placeWorkCfg
  dsimp only
  split
  · simp only [retargetCfg, initCfg, List.map_nil, ite_self]
    split <;> rfl
  · rfl

private abbrev postSource (ka kb : ℕ) : Fin (postCount ka kb) :=
  placeWorkIdx (0 + (ka + 1)) 0 (Fin.last (kb + 2))

private abbrev prefixIndex (ka kb : ℕ) (i : Fin (ka + 1)) : Fin (postCount ka kb) :=
  placeWorkIdx 0 (kb + 3) i

private abbrev postPrep {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) (target : Fin (ka + 1)) :=
  ofPlain (prepareWorkWord (postSource ka kb) (prefixIndex ka kb target))
    (postFirst ka body).adviceTape

private abbrev postReady {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) (target : Fin (ka + 1)) :=
  (postFirst ka body).sequence (postPrep ka body target) rfl

private theorem source_ne_prefix (ka kb : ℕ) (j : Fin (ka + 1)) :
    postSource ka kb ≠ prefixIndex ka kb j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [postSource, prefixIndex, placeWorkIdx_val, Fin.val_last] at hv
  have := j.isLt
  omega

private theorem ready_work {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) (p : Bool)
    (c : Cfg (kb + 2) body.machine.Q)
    (h : (∀ i, (c.work i).StartInvariant) ∧ c.output.StartInvariant) :
    ∀ i, (transitionTape ((postStage ka body p c).work i)).StartInvariant ∧
      1 ≤ (transitionTape ((postStage ka body p c).work i)).head := by
  intro i
  have ht : ((postStage ka body p c).work i).StartInvariant := by
    change (placeWorkCfg body.machine.retargetOutput (0 + (ka + 1)) 0 (fun _ => spare p)
      (body.machine.retargetCfg c)).work i |>.StartInvariant
    unfold placeWorkCfg
    dsimp only
    split
    · unfold retargetCfg
      dsimp only
      split
      · exact h.1 _
      · exact h.2
    · cases p
      · exact Tape.StartInvariant.init_nil
      · exact Tape.StartInvariant.init_nil.move .right
  exact ⟨by simpa only [Tape.StartInvariant, transitionTape_cells ht] using ht,
    one_le_head_transitionTape _ ht.1⟩

private theorem first_block_blank {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb) (p : Bool)
    (c : Cfg (kb + 2) body.machine.Q) (j : Fin (ka + 1)) :
    transitionTape ((postStage ka body p c).work (placeWorkIdx 0 (kb + 3) j)) = parkedBlank := by
  have hlt := j.isLt
  have hm : ¬placeWorkInMiddle (0 + (ka + 1)) (kb + 3) (post := 0) (placeWorkIdx 0 (kb + 3) j) := by
    simp only [placeWorkInMiddle, placeWorkIdx_val]
    omega
  exact (congrArg transitionTape (placeWorkCfg_work_extra body.machine.retargetOutput
    (0 + (ka + 1)) 0 (fun _ => spare p) (body.machine.retargetCfg c) _ hm)).trans
    (spare_transition p)

private theorem postReady_run {kb : ℕ} (ka : ℕ) (body : TimedOracleMachine kb)
    (oracle : Language) (target : Fin (ka + 1)) {raw mid : List Bool} {tg : ℕ}
    (hg : body.PrintsWithin oracle raw [] mid tg) :
    ∃ b t, t ≤ 2 * tg + 2 * mid.length + 14 ∧
      (postReady ka body target).ReachesIn oracle t ((postReady ka body target).initCfg raw []) b ∧
      (postReady ka body target).machine.halted b ∧
      b.input.StartInvariant ∧ Parked b.input ∧ b.output = parkedBlank ∧
      (∀ i, (b.work i).StartInvariant ∧ 1 ≤ (b.work i).head) ∧
      ∀ j, b.work (prefixIndex ka kb j) =
        if j = target then (Tape.init (mid.map Γ.ofBool)).move .right else parkedBlank := by
  let first := postFirst ka body
  let prep := postPrep ka body target
  let ready := postReady ka body target
  let src := postSource ka kb
  let dst := prefixIndex ka kb target
  obtain ⟨time, ht, c, hrun, hh, hout⟩ := hg
  obtain ⟨p, hs⟩ := postStage_reachesIn ka body oracle hrun false
  let a := postStage ka body p c
  change first.ReachesIn oracle time (postStage ka body false (body.initCfg raw [])) a at hs
  rw [postStage_init] at hs
  have hha : first.machine.halted a := hh
  have hinitW (i : Fin (kb + 2)) : ((body.initCfg raw []).work i).StartInvariant := by
    simp only [initCfg, List.map_nil, ite_self]
    exact Tape.StartInvariant.init_nil
  have hinv := body.reachesIn_startInvariant oracle hrun (Tape.StartInvariant.init_ofBool raw)
    hinitW Tape.StartInvariant.init_nil
  let inp := transitionInput a.input
  let work := fun i => transitionTape (a.work i)
  have hiSI : inp.StartInvariant := by
    change (transitionInput c.input).StartInvariant
    simpa only [Tape.StartInvariant, transitionInput_cells] using hinv.1
  have hi : Parked inp := ⟨transitionInput_head_ge _ hinv.1.1, hiSI.2⟩
  have hw := ready_work ka body p c hinv.2
  have hcSrc : a.work src = c.output := by
    exact (placeWorkCfg_work_middle body.machine.retargetOutput (0 + (ka + 1)) 0
      (fun _ => spare p) (body.machine.retargetCfg c) (Fin.last (kb + 2))).trans
      (retargetCfg_work_last body.machine c)
  have hsrc : (work src).HasOutput mid := by
    change (transitionTape (a.work src)).HasOutput mid
    rw [hcSrc]
    exact (Tape.hasOutput_congr (transitionTape_cells hinv.2.2) _).mpr hout
  have hbound := first.reachesIn_work_confined oracle hs (H := 0) (fun _ => init_confined [])
  have hhead : (work src).head ≤ time + 1 := by
    change (transitionTape (a.work src)).head ≤ _
    exact head_transitionTape_le (by rw [hcSrc]; exact hinv.2.2.1) (by simpa using (hbound src).1)
  have hblank := first_block_blank ka body p c target
  obtain ⟨b, tb, htb, hb, hhb, hbi, hbo, hbd, hbf, hbSI⟩ :=
    prepareWorkWord_run src dst (source_ne_prefix ka kb target) inp work mid (time + 1)
      hi hw hsrc hhead hblank
  have hstart : prep.sequenceStart first a =
      (⟨prep.machine.qstart, inp, work, parkedBlank⟩ : Cfg _ prep.machine.Q) :=
    Cfg.ext rfl rfl rfl (spare_transition p)
  have hb' := ofPlain_reachesIn prep.machine prep.adviceTape oracle hb
  rw [← hstart] at hb'
  have hbp : Parked b.input := hbi.symm ▸ hi
  have hs' : first.ReachesIn oracle time (first.machine.initCfg raw) a := hs
  have hr := sequence_reachesIn first prep rfl oracle hs' hha hb'
  have hin : phase1Wrap first.machine prep.machine (first.machine.initCfg raw) =
      ready.initCfg raw [] := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) rfl
    change Tape.init [] = Tape.init (if i = ready.adviceTape then [] else [])
    rw [ite_self]
  rw [hin] at hr
  refine ⟨_, _, by omega, hr, (phase2Wrap_halted_iff first.machine prep.machine _).mpr hhb,
    hbi.symm ▸ hiSI, hbp, hbo, hbSI, ?_⟩
  intro j
  by_cases hj : j = target
  · rw [ite_eq_left hj, hj]
    exact hbd
  rw [ite_eq_right hj]
  have hne : prefixIndex ka kb j ≠ dst := fun h => hj (placeWorkIdx_injective 0 (kb + 3) h)
  exact (hbf _ (source_ne_prefix ka kb j).symm hne).trans (first_block_blank ka body p c j)

private abbrev postLast {ka kb : ℕ} (body : TimedOracleMachine kb) (ordinary : TM ka) :=
  ofPlain (placeWorkTM 0 (kb + 3) (retargetInputStarted ordinary)) (postFirst ka body).adviceTape

/-- Run an oracle computation and process the printed word with an ordinary machine. -/
abbrev postcomposePlain {ka kb : ℕ} (body : TimedOracleMachine kb) (ordinary : TM ka) :=
  (postReady ka body (Fin.last ka)).sequence (postLast body ordinary) rfl

/-- The ordinary stage uses the intermediate word's length. -/
theorem postcomposePlain_printsWithin {ka kb : ℕ} {body : TimedOracleMachine kb} {ordinary : TM ka}
    (oracle : Language) {raw mid : List Bool} {tg : ℕ}
    (hg : body.PrintsWithin oracle raw [] mid tg) {f : List Bool → List Bool} {clock : ℕ → ℕ}
    (hf : ordinary.ComputesInTime f clock) :
    (postcomposePlain body ordinary).PrintsWithin oracle raw [] (f mid)
      (2 * tg + 2 * mid.length + clock mid.length + 15) := by
  let first := postReady ka body (Fin.last ka)
  let last := postLast body ordinary
  obtain ⟨b, tb, htb, hb, hhb, _, hbp, hbo, hbSI, hbShape⟩ :=
    postReady_run ka body oracle (Fin.last ka) hg
  have hbor : Parked b.output := hbo.symm ▸ parked_init_input []
  obtain ⟨_, d, td, htd, hd, _, hdo, hout⟩ :=
    placeWorkTM_retargetInputStarted_computesVirtual ordinary 0 (kb + 3) b.work hf mid b.input
      (fun i _ => (hbSI i).1) (fun i _ => (hbSI i).2)
  have hlast : placeWorkCfg (retargetInputStarted ordinary) 0 (kb + 3) b.work
      (retargetInputStartedCfg ordinary mid b.input) = last.sequenceStart first b := by
    refine Cfg.ext rfl hbp.transitionInput_eq_self.symm (funext fun i => ?_) ?_
    · change _ = transitionTape (b.work i)
      rw [transitionTape_eq_self ((hbSI i).1.2 _ (hbSI i).2)]
      by_cases hm : placeWorkInMiddle 0 (ka + 1) (post := kb + 3) i
      · let j := placeWorkCoord 0 (ka + 1) (post := kb + 3) i hm
        have hj : placeWorkIdx 0 (kb + 3) j = i :=
          placeWorkIdx_placeWorkCoord (pre := 0) (n := ka + 1) (post := kb + 3) i hm
        rw [← hj, placeWorkCfg_work_middle]
        change _ = b.work (prefixIndex ka kb j)
        rw [hbShape]
        by_cases h : j = Fin.last ka
        · rw [ite_eq_left h, h]
          exact retargetInputStartedCfg_work_last ordinary mid b.input
        · rw [ite_eq_right h]
          have hjlt : j.val < ka := by
            have := j.isLt
            have hjne : j.val ≠ ka := fun e => h (Fin.ext e)
            omega
          exact retargetInputStartedCfg_work_lt ordinary mid b.input j hjlt
      · exact placeWorkCfg_work_extra _ _ _ _ _ i hm
    · change parkedBlank = transitionTape b.output
      rw [hbor.transitionTape_eq_self, hbo]
  rw [hlast] at hd
  have hd' := ofPlain_reachesIn last.machine last.adviceTape oracle hd
  have hr := sequence_reachesIn first last rfl oracle hb hhb hd'
  have hin : phase1Wrap first.machine last.machine (first.initCfg raw []) =
      (postcomposePlain body ordinary).initCfg raw [] := rfl
  rw [hin] at hr
  exact ⟨_, by omega, _, hr, (phase2Wrap_halted_iff first.machine last.machine _).mpr hdo, hout⟩

private abbrev callDestination (k : ℕ) : Fin (k + 4) := ⟨k + 2, by omega⟩

private theorem first_advice_not_in_prefix {kb : ℕ} (body : TimedOracleMachine kb) (k : ℕ) :
    ¬placeWorkInMiddle 0 (k + 4) (post := kb + 3) (postFirst (k + 3) body).adviceTape := by
  intro h
  have hv := h.2
  change (placeWorkIdx (0 + (k + 3 + 1)) 0 body.onWorkOutput.adviceTape).val < 0 + (k + 4) at hv
  rw [placeWorkIdx_val] at hv
  omega

private abbrev composedTail {kb kc : ℕ} (first : TimedOracleMachine kb)
    (last : TimedOracleMachine kc) :=
  last.workCallSuffix (kb + 1) (postFirst (kc + 3) first).adviceTape
    (first_advice_not_in_prefix first kc)

/-- Compose two timed oracle machines on inputs with empty advice. -/
abbrev composeEmptyAdvice {kb kc : ℕ} (first : TimedOracleMachine kb)
    (last : TimedOracleMachine kc) :=
  (postReady (kc + 3) first (callDestination kc)).sequence
    (composedTail first last) rfl

end RelativizedClasses.TimedOracleMachine
