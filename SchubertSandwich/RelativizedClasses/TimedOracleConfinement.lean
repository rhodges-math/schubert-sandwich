import SchubertSandwich.RelativizedClasses.TimedOracleMachine
import Complexitylib.Models.TuringMachine.Combinators.Internal.SentinelStep
import Complexitylib.Models.TuringMachine.Internal
import Complexitylib.Models.TuringMachine.Subroutines.MoveLeftStep

/-! # Tape bounds for a timed oracle run -/

namespace RelativizedClasses.TimedOracleMachine

open Complexity

/-- A tape has no writes or head positions beyond the displayed frontier. -/
def TapeConfined (t : Tape) (H : ℕ) : Prop :=
  t.head ≤ H ∧ ∀ i, H < i → t.cells i = Γ.blank

/-- The frontier is an upper bound and can be increased. -/
theorem TapeConfined.mono {t : Tape} {H J : ℕ} (h : TapeConfined t H) (hle : H ≤ J) :
    TapeConfined t J :=
  ⟨h.1.trans hle, fun i hi => h.2 i (hle.trans_lt hi)⟩

/-- A binary input starts at the left marker and is confined by its length. -/
theorem init_confined (x : List Bool) : TapeConfined (Tape.init (x.map Γ.ofBool)) x.length := by
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  have hi0 : i ≠ 0 := by omega
  have hix : x.length ≤ i - 1 := by omega
  simp only [Tape.init, hi0, ↓reduceIte, List.getElem?_map,
    List.getElem?_eq_none_iff.mpr hix, Option.map_none, Option.getD_none]

private theorem move_confined {t : Tape} {H : ℕ} (h : TapeConfined t H) (d : Dir3) :
    TapeConfined (t.move d) (H + 1) :=
  ⟨(Tape.head_move_le _ _).trans (Nat.succ_le_succ h.1), fun i hi => by
    rw [Tape.move_cells]
    exact h.2 i (Nat.lt_of_succ_lt hi)⟩

private theorem write_move_confined {t : Tape} {H : ℕ} (h : TapeConfined t H) (s : Γw) (d : Dir3) :
    TapeConfined (t.writeAndMove s d) (H + 1) := by
  apply move_confined
  refine ⟨by simpa only [Tape.write_head] using h.1, fun i hi => ?_⟩
  have ht := h.1
  have hne : i ≠ t.head := by omega
  simp only [Tape.write]
  split
  · exact h.2 i hi
  · change Function.update t.cells t.head s.toΓ i = Γ.blank
    rw [Function.update_of_ne hne]
    exact h.2 i hi

private theorem plain_step_confined {k : ℕ} (M : TM k) {c d : Cfg k M.Q} {H : ℕ}
    (hs : M.step c = some d) (hi : TapeConfined c.input H)
    (hw : ∀ i, TapeConfined (c.work i) H) (ho : TapeConfined c.output H) :
    TapeConfined d.input (H + 1) ∧ (∀ i, TapeConfined (d.work i) (H + 1)) ∧
      TapeConfined d.output (H + 1) := by
  have hne := TM.state_ne_qhalt_of_step hs
  simp only [TM.step, hne, ↓reduceIte, Option.some.injEq] at hs
  rw [← hs]
  exact ⟨move_confined hi _, fun i => write_move_confined (hw i) _ _, write_move_confined ho _ _⟩

private theorem step_confined {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} {H : ℕ}
    (hs : M.step oracle c = some d) (hi : TapeConfined c.input H)
    (hw : ∀ i, TapeConfined (c.work i) H) (ho : TapeConfined c.output H) :
    TapeConfined d.input (H + 1) ∧ (∀ i, TapeConfined (d.work i) (H + 1)) ∧
      TapeConfined d.output (H + 1) := by
  cases hq : M.queryAt c.state with
  | none =>
    exact plain_step_confined M.machine ((M.step_of_no_query oracle hq).symm.trans hs) hi hw ho
  | some call =>
    obtain ⟨tape, answer⟩ := call
    have he : c.state ≠ M.machine.qhalt := by
      intro he
      rw [M.step_of_halted oracle he] at hs
      contradiction
    rw [Option.some.inj (hs.symm.trans (M.step_of_query_instruction oracle he hq))]
    exact ⟨hi.mono (Nat.le_succ _), fun i => (hw i).mono (Nat.le_succ _), ho.mono (Nat.le_succ _)⟩

private theorem step_work_confined {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} {H : ℕ}
    (hs : M.step oracle c = some d) (hw : ∀ i, TapeConfined (c.work i) H) :
    ∀ i, TapeConfined (d.work i) (H + 1) := by
  cases hquery : M.queryAt c.state with
  | none =>
    have step := (M.step_of_no_query oracle hquery).symm.trans hs
    have hne := TM.state_ne_qhalt_of_step step
    simp only [TM.step, hne, ↓reduceIte, Option.some.injEq] at step
    rw [← step]
    intro i
    exact write_move_confined (hw i) _ _
  | some call =>
    obtain ⟨tape, answer⟩ := call
    have he : c.state ≠ M.machine.qhalt := by
      intro he
      rw [M.step_of_halted oracle he] at hs
      contradiction
    rw [Option.some.inj (hs.symm.trans (M.step_of_query_instruction oracle he hquery))]
    exact fun i => (hw i).mono (Nat.le_succ _)

/-- Confinement of the work block does not depend on the unused real input. -/
theorem reachesIn_work_confined {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} {steps : ℕ} (h : M.ReachesIn oracle steps c d)
    {H : ℕ} (hw : ∀ i, TapeConfined (c.work i) H) :
    ∀ i, TapeConfined (d.work i) (H + steps) := by
  induction h generalizing H with
  | zero => exact hw
  | succ hs _ ih =>
    simpa only [Nat.add_right_comm, Nat.add_assoc] using ih (step_work_confined M oracle hs hw)

/-- Timed oracle instructions preserve the left-marker invariant of every tape. -/
theorem reachesIn_startInvariant {k : ℕ} (M : TimedOracleMachine k) (oracle : Language)
    {c d : Cfg (k + 2) M.machine.Q} {steps : ℕ} (h : M.ReachesIn oracle steps c d)
    (hi : c.input.StartInvariant) (hw : ∀ i, (c.work i).StartInvariant)
      (ho : c.output.StartInvariant) :
    d.input.StartInvariant ∧ (∀ i, (d.work i).StartInvariant) ∧ d.output.StartInvariant := by
  induction h with
  | zero => exact ⟨hi, hw, ho⟩
  | @succ a b t d hs _ ih =>
    have hnext : b.input.StartInvariant ∧ (∀ i, (b.work i).StartInvariant) ∧
        b.output.StartInvariant := by
      cases hquery : M.queryAt a.state with
      | none =>
        exact TM.startInvariant_reachesIn M.machine
          (.step ((M.step_of_no_query oracle hquery).symm.trans hs) .zero) hi hw ho
      | some call =>
        obtain ⟨tape, answer⟩ := call
        have he : a.state ≠ M.machine.qhalt := by
          intro he
          rw [M.step_of_halted oracle he] at hs
          contradiction
        rw [Option.some.inj (hs.symm.trans (M.step_of_query_instruction oracle he hquery))]
        exact ⟨hi, hw, ho⟩
    exact ih hnext.1 hnext.2.1 hnext.2.2

/-- Parking a valid tape preserves all cells. -/
theorem transitionTape_cells {t : Tape} (h : Tape.StartInvariant t) :
    (TM.transitionTape t).cells = t.cells := by
  unfold TM.transitionTape
  rw [TM.writeAndMove_readBack_of_startInvariant _ h, Tape.move_cells]

/-- One ordinary transition of the parking seam extends the known frontier by at most one. -/
theorem transitionTape_confined {t : Tape} {B : ℕ}
    (hinv : t.StartInvariant) (hb : TapeConfined t B) :
    (TM.transitionTape t).StartInvariant ∧ TapeConfined (TM.transitionTape t) (B + 1) := by
  have hc := transitionTape_cells hinv
  have hh : (TM.transitionTape t).head ≤ B + 1 := by
    unfold TM.transitionTape
    rw [TM.writeAndMove_readBack_of_startInvariant _ hinv]
    exact (Tape.head_move_le _ _).trans (Nat.succ_le_succ hb.1)
  have hi : (TM.transitionTape t).StartInvariant := by
    unfold Tape.StartInvariant at *
    rwa [hc]
  exact ⟨hi, hh, fun i hi => (congrFun hc i).trans (hb.2 i (Nat.lt_of_succ_lt hi))⟩

end RelativizedClasses.TimedOracleMachine
