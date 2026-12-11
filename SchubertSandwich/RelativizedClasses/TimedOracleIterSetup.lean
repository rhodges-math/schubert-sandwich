import SchubertSandwich.RelativizedClasses.TimedOracleIterate

/-! # Preparing the exact initial accumulator and scratch registers -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

/-- The ordinary preparation pairs the empty accumulator with the input. -/
abbrev timedIterSetup {k : ℕ} (M : TimedOracleMachine k) (budget : Polynomial ℕ) :=
  ofPlain (seqTM (iterSetup (k + 2) budget) (iterTail (k + 2))) M.timedIterBody.adviceTape

/-- Setup yields an immutable parked input and the canonical loop entry. -/
theorem timedIterSetup_run {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (p : Polynomial ℕ) (x : List Bool) (H : ℕ) (hH : H = p.eval x.length) (hh : x.length + 4 ≤ H) :
    ∃ d t, t ≤ setupBound p x.length + 1 + tailBound (k + 2) H (pair [] x).length ∧
      (M.timedIterSetup p).ReachesIn oracle t ((M.timedIterSetup p).initCfg x []) d ∧
      (M.timedIterSetup p).machine.halted d ∧ Parked d.input ∧ d.input.StartInvariant ∧
      d.output = parkedBlank ∧
      d.work = (M.timedIterEntry d.input (regTape x.length) (regTape H) H (pair [] x)).work := by
  let setup := iterSetup (k + 2) p
  let tail := iterTail (k + 2)
  let machine := setup.seqTM tail
  let initial := fun i : Fin (3 + (k + 2 + 2) + 0) => Tape.init ([] : List Γ)
  obtain ⟨s, v, hv, hs, hstop, hsi, ho, hres, hb, hrf, hwf, hjunk⟩ :=
    iterSetup_hoareTime (k := k + 2) p x H hH hh
      (Tape.init (x.map Γ.ofBool)) initial (Tape.init []) ⟨rfl, rfl, rfl⟩
  let input := transitionInput s.input
  let work := fun i => transitionTape (s.work i)
  let output := transitionTape s.output
  have hiEq : input = ⟨max s.input.head 1, s.input.cells⟩ :=
    move_idleDir_eq_of_startInvariant hsi
  have hi : Parked input := by rw [hiEq]; exact ⟨le_max_right _ _, hsi.2⟩
  have hiSI : input.StartInvariant := by rw [hiEq]; exact hsi
  have ho' : output = parkedBlank := by
    change transitionTape s.output = _
    rw [ho]
    exact transitionTape_eq_self parked_parkedBlank.read_ne_start
  have hres' : (work (resIdx (k := k + 2))).HasOutput (pair [] x) := by
    change (transitionTape (s.work (resIdx (k := k + 2)))).HasOutput _
    exact (Tape.hasOutput_congr (transitionTape_cells (hb (Fin.last (k + 3))).1) _).mpr hres
  have hb' (j : Fin (k + 2 + 2)) :
      (work (appIdx j)).StartInvariant ∧ TapeConfined (work (appIdx j)) H := by
    have h := (hb j).1
    change (transitionTape (s.work (appIdx j))).StartInvariant ∧
      TapeConfined (transitionTape (s.work (appIdx j))) H
    rw [transitionTape_of_startInvariant h]
    exact ⟨h, max_le (hb j).2.1 (by omega), (hb j).2.2⟩
  have hrf' : work (rfIdx (k := k + 2)) = regTape x.length := by
    change transitionTape (s.work _) = _
    rw [hrf]
    exact transitionTape_eq_self (parked_regTape _).read_ne_start
  have hwf' : work (wfIdx (k := k + 2)) = regTape H := by
    change transitionTape (s.work _) = _
    rw [hwf]
    exact transitionTape_eq_self (parked_regTape _).read_ne_start
  have hjunk' : work (junkIdx (k := k + 2)) = regTape H := by
    change transitionTape (s.work _) = _
    rw [hjunk]
    exact transitionTape_eq_self (parked_regTape _).read_ne_start
  have hlen : (pair [] x).length + 1 ≤ H := by rw [pair_length]; simp; omega
  obtain ⟨r, u, hu, hr, hhalt, hri, hro, hrF, hrJ, hrW, hrA⟩ :=
    iterTail_hoareTime M.machine H (pair [] x) hlen input hi hiSI
      (regTape x.length) (regTape H) (parked_regTape _) (startInvariant_regTape _)
      (parked_regTape _) (startInvariant_regTape _) input work output
      ⟨rfl, ho', hres', hb', hrf', hwf', hjunk'⟩
  let d := phase2Wrap setup tail r
  have hwhole := seqTM_reachesIn_of_reachesIn setup tail hs hstop hr
  have hinit : (M.timedIterSetup p).initCfg x [] = machine.initCfg x := by
    refine Cfg.ext rfl rfl ?_ rfl
    funext i
    change Tape.init (if i = (M.timedIterSetup p).adviceTape then [] else []) = Tape.init []
    rw [ite_self]
  refine ⟨d, v + 1 + u, by omega, ?_, congrArg Sum.inr hhalt,
    hri.symm ▸ hi, hri.symm ▸ hiSI, hro, ?_⟩
  · rw [hinit]
    exact ofPlain_reachesIn machine M.timedIterBody.adviceTape oracle hwhole
  · funext i
    let frame := bookTapes (k := k + 2) (regTape x.length) (regTape H) H
    let entry := M.workCallEntry r.input (pair [] x) []
    change r.work i = (placeWorkCfg M.workCall.machine 3 0 frame entry).work i
    rcases layout_cases i with he | he | he | ⟨j, he⟩
    · subst i
      exact hrF.trans ((placeWorkCfg_work_extra M.workCall.machine 3 0 frame
        entry _ rfIdx_not_middle).trans
        (bookTapes_rf _ _ _)).symm
    · subst i
      exact hrW.trans ((placeWorkCfg_work_extra M.workCall.machine 3 0 frame
        entry _ wfIdx_not_middle).trans
        (bookTapes_wf _ _ _)).symm
    · subst i
      exact hrJ.trans ((placeWorkCfg_work_extra M.workCall.machine 3 0 frame
        entry _ junkIdx_not_middle).trans
        (bookTapes_junk _ _ _)).symm
    · subst i
      exact (hrA j).trans ((placeWorkCfg_work_middle M.workCall.machine 3 0 frame entry j).trans
        (workCallEntry_applyPre M r.input _ _)).symm

end RelativizedClasses.TimedOracleMachine
