import SchubertSandwich.RelativizedClasses.TimedOracleConfinement
import SchubertSandwich.RelativizedClasses.TimedOracleWorkCall
import SchubertSandwich.RelativizedClasses.TimedOraclePlacement
import SchubertSandwich.RelativizedClasses.TimedOracleSequence
import Complexitylib.Classes.P.Cobham.Internal.Iterate

/-! # Reusing bounded scratch for timed oracle computations -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity Complexity.TM

/-- An oracle call enters with the same parked tapes as the ordinary work-to-work evaluator. -/
theorem workCallEntry_applyPre {k : ℕ} (M : TimedOracleMachine k) (input : Tape) (y : List Bool)
    (i : Fin (k + 2 + 2)) :
    (M.workCallEntry input y []).work i = TM.applyPre M.machine y input i := by
  rw [workCallEntry_work, applyPre_eq]
  by_cases hi : i = (Fin.last (k + 2)).castSucc
  · subst i
    rw [ite_eq_left rfl, ite_eq_left (show ((Fin.last (k + 2)).castSucc).val = k + 2 from rfl)]
  · have he : i.val ≠ k + 2 := fun h => hi (Fin.ext h)
    rw [ite_eq_right hi, ite_eq_right he]
    split <;> rfl

private theorem parked_confined (bits : List Bool) :
    TapeConfined ((Tape.init (bits.map Γ.ofBool)).move Dir3.right) (max bits.length 1) := by
  refine ⟨le_max_right _ _, fun i hi => ?_⟩
  rw [Tape.move_cells]
  exact (init_confined bits).2 i ((le_max_left _ _).trans_lt hi)

private theorem workCallEntry_confined {k : ℕ} (M : TimedOracleMachine k) (input : Tape)
    (y : List Bool) (i : Fin (k + 2 + 2)) :
    TapeConfined ((M.workCallEntry input y []).work i) (max y.length 1) := by
  rw [workCallEntry_work]
  split
  · exact parked_confined y
  · split <;> exact (parked_confined []).mono (le_max_right _ _)

private theorem workCallEntry_startInvariant {k : ℕ} (M : TimedOracleMachine k) (input : Tape)
    (y : List Bool) (i : Fin (k + 2 + 2)) :
    ((M.workCallEntry input y []).work i).StartInvariant := by
  rw [workCallEntry_work]
  exact (Tape.StartInvariant.init_ofBool _).move _

private abbrev iterCall {k : ℕ} (M : TimedOracleMachine k) := M.workCall.placePrefix 3

private abbrev resetAfter {k : ℕ} (M : TimedOracleMachine k) :=
  ofPlain (iterTail (k + 2)) (iterCall M).adviceTape

/-- Perform one oracle operation, copy its result to the next entry and reset its scratch. -/
abbrev timedIterBody {k : ℕ} (M : TimedOracleMachine k) :=
  (iterCall M).sequence (resetAfter M) rfl

/-- The canonical start of an iteration with a raw accumulator and fixed registers. -/
def timedIterEntry {k : ℕ} (M : TimedOracleMachine k)
    (input fuel junk : Tape) (budget : ℕ) (accumulator : List Bool) :
    Cfg (3 + (k + 2 + 2) + 0) M.timedIterBody.machine.Q :=
  let first := iterCall M
  let frame := bookTapes (k := k + 2) fuel junk budget
  phase1Wrap first.machine (resetAfter M).machine
    (placeWorkCfg M.workCall.machine 3 0 frame (M.workCallEntry input accumulator []))

/-- One iteration has the exact logical result with a linear scratch-reset cost. -/
theorem timedIterBody_run {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    (input fuel junk : Tape) (H : ℕ) (hi : Parked input) (hiSI : input.StartInvariant)
    (hf : Parked fuel) (hfSI : fuel.StartInvariant) (hj : Parked junk) (hjSI : junk.StartInvariant)
    {x y : List Bool} {time : ℕ} (hp : M.PrintsAt oracle x [] y time)
    (hH : max x.length 1 + time + 2 ≤ H) (hy : y.length + 1 ≤ H) :
    ∃ d s, s ≤ time + 2 + tailBound (k + 2) H y.length ∧
      M.timedIterBody.ReachesIn oracle s (M.timedIterEntry input fuel junk H x) d ∧
      M.timedIterBody.machine.halted d ∧ d.input = input ∧ d.output = parkedBlank ∧
      d.work = (M.timedIterEntry input fuel junk H y).work := by
  let first := iterCall M
  let last := resetAfter M
  let frame := bookTapes (k := k + 2) fuel junk H
  obtain ⟨d, hd, hhalt, hinput, hout, hresult⟩ := M.workCall_run oracle input hi.read_ne_start hp
  have hframe (i : Fin (3 + (k + 2 + 2) + 0))
      (hm : ¬placeWorkInMiddle 3 (k + 2 + 2) i) : Parked (frame i) :=
    ⟨bookTapes_head hf hj i hm, (bookTapes_startInvariant hfSI hjSI i hm).2⟩
  have hrun := M.workCall.placePrefix_reachesIn_mapped oracle 3 frame
    (fun i hm => (hframe i hm).read_ne_start) hd
  let endFirst := placeWorkCfg M.workCall.machine 3 0 frame d
  let middle := last.sequenceStart first endFirst
  have hi' : middle.input = input := by
    change TM.transitionInput d.input = _
    rw [hinput, TM.transitionInput_eq_self hi.read_ne_start]
  have ho' : middle.output = parkedBlank := by
    change TM.transitionTape d.output = _
    rw [hout, TM.transitionTape_eq_self parked_parkedBlank.read_ne_start]
    rfl
  have hext (i : Fin (3 + (k + 2 + 2) + 0)) (hm : ¬placeWorkInMiddle 3 (k + 2 + 2) i) :
      middle.work i = frame i := by
    change TM.transitionTape (endFirst.work i) = _
    have he := placeWorkCfg_work_extra M.workCall.machine 3 0 frame d i hm
    exact (congrArg TM.transitionTape he).trans (TM.transitionTape_eq_self
      (hframe i hm).read_ne_start)
  have hSIwork := (M.workCall.reachesIn_startInvariant oracle hd hiSI
    (workCallEntry_startInvariant M input x) (Tape.StartInvariant.init_nil.move Dir3.right)).2.1
  have hwork := M.workCall.reachesIn_work_confined oracle hd (workCallEntry_confined M input x)
  have hmid (i : Fin (k + 2 + 2)) :
      middle.work (appIdx i) = TM.transitionTape (d.work i) := by
    change TM.transitionTape (endFirst.work (appIdx i)) = _
    exact congrArg TM.transitionTape (placeWorkCfg_work_middle M.workCall.machine 3 0 frame d i)
  have hconf (i : Fin (k + 2 + 2)) :
      (middle.work (appIdx i)).StartInvariant ∧ TapeConfined (middle.work (appIdx i)) H := by
    rw [hmid]
    obtain ⟨hs, hb⟩ := transitionTape_confined (hSIwork i) (hwork i)
    exact ⟨hs, hb.mono (by omega)⟩
  have hres : (middle.work (resIdx (k := k + 2))).HasOutput y := by
    rw [show resIdx (k := k + 2) = appIdx (Fin.last (k + 3)) from rfl, hmid]
    exact (Tape.hasOutput_congr (transitionTape_cells (hSIwork _)) _).mpr hresult
  let tail := iterTail (k + 2)
  obtain ⟨e, u, hu, htail, hh, hfinal⟩ :=
    iterTail_hoareTime M.machine H y hy input hi hiSI fuel junk hf hfSI hj hjSI
      middle.input middle.work middle.output ⟨hi', ho', hres, hconf,
        (hext _ rfIdx_not_middle).trans (bookTapes_rf _ _ _),
        (hext _ wfIdx_not_middle).trans (bookTapes_wf _ _ _),
        (hext _ junkIdx_not_middle).trans (bookTapes_junk _ _ _)⟩
  let f := phase2Wrap first.machine tail e
  obtain ⟨hfi, hfo, hrf, hjunk, hwf, happ⟩ := hfinal
  have htail' : last.ReachesIn oracle u middle e :=
    ofPlain_reachesIn tail first.adviceTape oracle htail
  have hr := sequence_reachesIn first last rfl oracle hrun hhalt htail'
  refine ⟨f, time + 1 + 1 + u, by omega, hr, congrArg Sum.inr hh, hfi, hfo, ?_⟩
  funext i
  let ready := M.workCallEntry input y []
  change e.work i = (placeWorkCfg M.workCall.machine 3 0 frame ready).work i
  rcases layout_cases i with he | he | he | ⟨j, he⟩
  · subst i
    exact hrf.trans ((placeWorkCfg_work_extra M.workCall.machine 3 0 frame ready
      _ rfIdx_not_middle).trans
      (bookTapes_rf _ _ _)).symm
  · subst i
    exact hwf.trans ((placeWorkCfg_work_extra M.workCall.machine 3 0 frame ready
      _ wfIdx_not_middle).trans
      (bookTapes_wf _ _ _)).symm
  · subst i
    exact hjunk.trans ((placeWorkCfg_work_extra M.workCall.machine 3 0 frame
      ready _ junkIdx_not_middle).trans
      (bookTapes_junk _ _ _)).symm
  · subst i
    exact (happ j).trans ((placeWorkCfg_work_middle M.workCall.machine 3 0 frame ready j).trans
      (workCallEntry_applyPre M input y j)).symm

end RelativizedClasses.TimedOracleMachine
