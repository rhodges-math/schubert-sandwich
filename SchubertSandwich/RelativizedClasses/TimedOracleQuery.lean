import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Placement
import Complexitylib.Models.TuringMachine.Lift
import Complexitylib.Models.TuringMachine.Combinators.Internal.Seq

/-! # One timed oracle query after a deterministic computation

The ordinary machine writes the query to a work tape. Its terminal state
requests the oracle answer, which is written as an exact one-bit output.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

private def queryPrefix {k : ℕ} (M : TM k) : TM (0 + k + 2) :=
  TM.placeWorkTM 0 1 M.retargetOutput

private def queryIndex (k : ℕ) : Fin (0 + k + 2) :=
  TM.placeWorkIdx 0 1 (Fin.last k)

private def answerMachine (k : ℕ) : TM k where
  Q := Bool ⊕ Bool
  qstart := Sum.inl false
  qhalt := Sum.inl true
  δ q i w o :=
    match q with
    | Sum.inl _ => TM.allIdle (Sum.inl true) i w o
    | Sum.inr bit =>
        (if o = Γ.start then Sum.inr bit else Sum.inl true,
          fun j => TM.readBackWrite (w j),
          Γw.ofBool bit, TM.idleDir i, fun j => TM.idleDir (w j), TM.idleDir o)
  δ_right_of_start := by
    intro q i w o
    cases q
    · exact TM.rightOfStart_allIdle ..
    · exact ⟨TM.idleDir_right_of_start, fun _ => TM.idleDir_right_of_start,
        TM.idleDir_right_of_start⟩

/-- Start ordinary preprocessing with the advice word on a designated work tape. -/
def advisedInitCfg {k : ℕ} (first : TM (k + 2)) (adviceTape : Fin (k + 2))
    (input advice : List Bool) : Cfg (k + 2) first.Q :=
  ⟨first.qstart, Tape.init (input.map Γ.ofBool),
    fun i => Tape.init (if i = adviceTape then advice.map Γ.ofBool else []), Tape.init []⟩

/-- At the end of ordinary preprocessing, query the prepared tape and print the answer. -/
abbrev queryAfter {k : ℕ} (first : TM (k + 2)) (queryTape adviceTape : Fin (k + 2))
    (hne : queryTape ≠ adviceTape) : TimedOracleMachine k where
  machine := TM.seqTM first (answerMachine (k + 2))
  adviceTape := adviceTape
  queryAt := fun
    | .inl q => if q = first.qhalt then some (queryTape, fun bit => .inr (.inr bit)) else none
    | .inr _ => none
  queryTape_ne_adviceTape := by
    rintro (q | q) call hcall heq
    · by_cases hq : q = first.qhalt
      · simp only [hq, ↓reduceIte, Option.some.injEq] at hcall
        exact hne ((congrArg Prod.fst hcall).trans heq)
      · simp [hq] at hcall
    · contradiction

/-- Compute the query with an ordinary machine, then print the returned bit. -/
abbrev queryThenAnswer {k : ℕ} (M : TM k) : TimedOracleMachine (0 + k) :=
  queryAfter (queryPrefix M) (queryIndex k) (Fin.last (0 + k + 1)) (by
    intro h
    have hv := congrArg Fin.val h
    simp only [queryIndex, TM.placeWorkIdx_val, Fin.val_last] at hv
    omega)

private theorem queryPrefixRun {k : ℕ} (M : TM k) (x y : List Bool) {bound : ℕ}
    (h : ∃ c t, t ≤ bound ∧ M.reachesIn t (M.initCfg x) c ∧ M.halted c ∧ c.output.HasOutput y) :
    ∃ c t, t ≤ bound ∧ (queryPrefix M).reachesIn t ((queryPrefix M).initCfg x) c ∧
      (queryPrefix M).halted c ∧ (c.work (queryIndex k)).HasOutput y ∧
      c.output.cells = (Tape.init []).cells ∧ c.output.head ≤ 1 := by
  obtain ⟨c₀, t, ht, hrun, hhalt, hprints⟩ := h
  obtain ⟨mid, hmrun, hmstate, hmwork, hmout, hmhead⟩ :=
    M.retargetOutput_reachesIn_init_boundary x hrun
  obtain ⟨last, hlrun, hlstate, _, hlout, hlshape⟩ :=
    TM.placeWorkTM_reachesIn_init M.retargetOutput 0 1 x hmrun
  refine ⟨last, t, ht, hlrun, hlstate.trans (hmstate.trans hhalt), ?_, ?_, ?_⟩
  · have hmid : (mid.work (Fin.last k)).HasOutput y := by rw [hmwork]; exact hprints
    rcases hlshape with hz | he
    · subst t
      have h₁ := TM.reachesIn_zero_iff.mp hmrun
      have h₂ := TM.reachesIn_zero_iff.mp hlrun
      rwa [← h₂, show (((queryPrefix M).initCfg x).work (queryIndex k)) =
        (M.retargetOutput.initCfg x).work (Fin.last k) by rfl, h₁]
    · rw [he]
      have hw := TM.placeWorkCfg_work_middle M.retargetOutput 0 1
        (fun _ => (Tape.init []).move Dir3.right) mid (Fin.last k)
      exact (Tape.hasOutput_congr (congrArg Tape.cells hw) y).mpr hmid
  · rw [hlout]
    exact hmout
  · rw [hlout]
    exact hmhead

private theorem queryAfter_leftRun {k : ℕ} (first : TM (k + 2)) (queryTape adviceTape : Fin (k + 2))
    (hne : queryTape ≠ adviceTape) (oracle : Language) {s : ℕ}
    {c d : Cfg (k + 2) first.Q} (h : first.reachesIn s c d) :
    (queryAfter first queryTape adviceTape hne).ReachesIn oracle s (TM.phase1Wrap first _ c)
      (TM.phase1Wrap first _ d) := by
  induction h with
  | zero => exact .zero
  | step hnext _ ih =>
    have hno {a b : Cfg (k + 2) first.Q} (hstep : first.step a = some b) :
        (queryAfter first queryTape adviceTape hne).queryAt (Sum.inl a.state) = none :=
      ite_eq_right (TM.state_ne_qhalt_of_step hstep)
    refine .succ (((queryAfter first queryTape adviceTape hne).step_of_no_query oracle
      (c := TM.phase1Wrap first (answerMachine _) _) (hno hnext)).trans
      (TM.seqTM_phase1_step first (answerMachine _) hnext)) ih

private theorem writeAnswerAtOne {n : ℕ} (bit : Bool) (c : Cfg n (answerMachine n).Q)
    (hs : c.state = Sum.inr bit) (hh : c.output.head = 1)
    (hc : c.output.cells = (Tape.init []).cells) :
    ∃ d, (answerMachine n).step c = some d ∧ (answerMachine n).halted d ∧
      d.output.HasOutput [bit] := by
  have hr : c.output.read = Γ.blank := by simp [Tape.read, hh, hc]
  let d : Cfg n (answerMachine n).Q :=
    { state := Sum.inl true
      input := c.input.move (TM.idleDir c.input.read)
      work := fun i => (c.work i).writeAndMove (TM.readBackWrite (c.work i).read)
        (TM.idleDir (c.work i).read)
      output := c.output.writeAndMove (Γw.ofBool bit) (TM.idleDir c.output.read) }
  refine ⟨d, ?_, rfl, ?_⟩
  · simp [TM.step, answerMachine, hs, hr, d]
  · refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i = 0 := by simpa using hi
      subst i
      cases bit <;> simp [d, Tape.move_cells, Tape.write, hh, Γw.ofBool, Γ.ofBool]
    · simp [d, Tape.move_cells, Tape.write, hh, hc]

private theorem answerMachineRun {n : ℕ} (bit : Bool) (c : Cfg n (answerMachine n).Q)
    (hs : c.state = Sum.inr bit) (hh : c.output.head ≤ 1)
    (hc : c.output.cells = (Tape.init []).cells) :
    ∃ d s, s ≤ 2 ∧ (answerMachine n).reachesIn s c d ∧ (answerMachine n).halted d ∧
      d.output.HasOutput [bit] := by
  rcases (show c.output.head = 0 ∨ c.output.head = 1 by omega) with h | h
  · have hr : c.output.read = Γ.start := by simp [Tape.read, h, hc]
    let c' : Cfg n (answerMachine n).Q :=
      { state := Sum.inr bit
        input := c.input.move (TM.idleDir c.input.read)
        work := fun i => (c.work i).writeAndMove (TM.readBackWrite (c.work i).read)
          (TM.idleDir (c.work i).read)
        output := c.output.writeAndMove (Γw.ofBool bit) Dir3.right }
    have hstep : (answerMachine n).step c = some c' := by
      simp [TM.step, answerMachine, hs, hr, c', TM.idleDir_right_of_start]
    have hhead : c'.output.head = 1 := by simp [c', Tape.move, Tape.write_head, h]
    have hcells : c'.output.cells = (Tape.init []).cells := by
      simp [c', Tape.move_cells, Tape.write, h, hc]
    obtain ⟨d, hd, hhalt, hout⟩ := writeAnswerAtOne bit c' rfl hhead hcells
    exact ⟨d, 2, le_rfl, .step hstep (.step hd .zero), hhalt, hout⟩
  · obtain ⟨d, hd, hhalt, hout⟩ := writeAnswerAtOne bit c hs h hc
    exact ⟨d, 1, by decide, .step hd .zero, hhalt, hout⟩

private theorem queryAfter_rightRun {k : ℕ} (first : TM (k + 2))
    (queryTape adviceTape : Fin (k + 2))
    (hne : queryTape ≠ adviceTape) (oracle : Language) {s : ℕ}
    {c d : Cfg (k + 2) (answerMachine (k + 2)).Q}
    (h : (answerMachine (k + 2)).reachesIn s c d) :
    (queryAfter first queryTape adviceTape hne).ReachesIn oracle s (TM.phase2Wrap first _ c)
      (TM.phase2Wrap first _ d) := by
  induction h with
  | zero => exact .zero
  | step hnext _ ih =>
    exact .succ (((queryAfter first queryTape adviceTape hne).step_of_no_query oracle rfl).trans
      (TM.seqTM_phase2_step first (answerMachine _) hnext)) ih

/-- An ordinary prefix can prepare a query using both the input and its advice. -/
theorem queryAfter_printsWithin {k : ℕ} (first : TM (k + 2)) (queryTape adviceTape : Fin (k + 2))
    (hne : queryTape ≠ adviceTape) (oracle : Language) (input advice query : List Bool) {bound : ℕ}
    (h : ∃ c t, t ≤ bound ∧ first.reachesIn t (advisedInitCfg first adviceTape input advice) c ∧
      first.halted c ∧ (c.work queryTape).HasOutput query ∧
      c.output.cells = (Tape.init []).cells ∧ c.output.head ≤ 1) :
    (queryAfter first queryTape adviceTape hne).PrintsWithin oracle input advice
      [decide (query ∈ oracle)] (bound + 3) := by
  obtain ⟨c, t, ht, hrun, hhalt, hquery, hcells, hhead⟩ := h
  let machine := queryAfter first queryTape adviceTape hne
  let start := TM.phase1Wrap first (answerMachine _) c
  have hstart : machine.ReachesIn oracle t (machine.initCfg input advice) start :=
    queryAfter_leftRun first queryTape adviceTape hne oracle hrun
  let bit := decide (query ∈ oracle)
  let answer : Cfg (k + 2) (answerMachine (k + 2)).Q :=
    { state := Sum.inr bit, input := c.input, work := c.work, output := c.output }
  have hstep : machine.step oracle start = some (TM.phase2Wrap first (answerMachine _) answer) := by
    refine machine.step_of_query oracle (tape := queryTape) (answer := fun b => Sum.inr (Sum.inr b))
      Sum.inl_ne_inr ?_ hquery
    exact ite_eq_left hhalt
  obtain ⟨d, s, hs, hrest, hfinal, hout⟩ := answerMachineRun bit answer rfl hhead hcells
  have hr := machine.reachesIn_trans oracle hstart
    ((machine.reachesIn_trans oracle (machine.reachesIn_single oracle hstep)
      (queryAfter_rightRun first queryTape adviceTape hne oracle hrest)))
  exact ⟨t + (1 + s), by omega, _, hr, congrArg Sum.inr hfinal, hout⟩

/-- With empty advice, querying an ordinary machine's output and printing the
answer adds at most three transitions. -/
theorem queryThenAnswer_printsWithin {k : ℕ} (M : TM k) (oracle : Language)
    (x y : List Bool) {bound : ℕ}
    (h : ∃ c t, t ≤ bound ∧ M.reachesIn t (M.initCfg x) c ∧ M.halted c ∧ c.output.HasOutput y) :
    (queryThenAnswer M).PrintsWithin oracle x [] [decide (y ∈ oracle)] (bound + 3) := by
  apply queryAfter_printsWithin
  have hstart : advisedInitCfg (queryPrefix M) (Fin.last (0 + k + 1)) x [] =
      (queryPrefix M).initCfg x := by
    unfold advisedInitCfg
    refine Cfg.ext rfl rfl ?_ rfl
    funext i
    simp
  rw [hstart]
  exact queryPrefixRun M x y h

end RelativizedClasses
