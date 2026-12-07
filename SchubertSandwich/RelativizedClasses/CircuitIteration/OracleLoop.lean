import SchubertSandwich.RelativizedClasses.CircuitIteration.LoopMachine
import SchubertSandwich.RelativizedClasses.NatOracleMachine

/-! # Repeating a packed-state oracle computation -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

/-- The same packed-state controller can repeat a body that has designated query states. -/
abbrev parkedOracleLoop {n : ℕ} (body : NatOracleMachine n) (register : Fin n) :
    NatOracleMachine n where
  program := parkedLoopTM body.program register
  queryTape := body.queryTape
  queryState := fun state => match state with
    | .inl q => decide (q ≠ body.program.qhalt) && body.queryState q
    | .inr _ => false
  afterQuery := fun state bit => match state with
    | .inl q => .inl (body.afterQuery q bit)
    | .inr stop => .inr stop

/-- The loop embedding preserves both deterministic and oracle transitions of its body. -/
theorem parkedOracleLoop_bodyStep {n : ℕ} (body : NatOracleMachine n) (reg : Fin n) (A : Set ℕ)
    {c d : Cfg n body.program.Q} (h : body.step A c = some d) :
    (parkedOracleLoop body reg).step A (wrapBody body.program reg c) =
      some (wrapBody body.program reg d) := by
  classical
  have globalAlive : (wrapBody body.program reg c).state ≠ (parkedLoopTM body.program reg).qhalt :=
    by simp [wrapBody, parkedLoopTM]
  unfold NatOracleMachine.step at h
  split at h
  · cases h
  rename_i bodyAlive
  unfold NatOracleMachine.step
  rw [ite_eq_right globalAlive]
  change (if decide (c.state ≠ body.program.qhalt) && body.queryState c.state then _ else _) = _
  rw [decide_eq_true bodyAlive, Bool.true_and]
  split at h
  · rename_i queries
    rw [ite_eq_left queries, ← Option.some.inj h]
    rfl
  · rename_i noQuery
    rw [ite_eq_right noQuery]
    simp only [TM.step, ite_eq_right bodyAlive, Option.some.injEq] at h
    rw [← h]
    simp only [TM.step, parkedLoopTM, wrapBody, Sum.inl_ne_inr, ite_false,
      ite_eq_right bodyAlive]

/-- At the end of a nonterminal round, the parked tape contents are the next round's input. -/
theorem parkedOracleLoop_restart {n : ℕ} (body : NatOracleMachine n) (reg : Fin n) (A : Set ℕ)
    {c : Cfg n body.program.Q} (halted : body.program.halted c) (hi : Parked c.input)
    (hw : ∀ j, Parked (c.work j)) (ho : Parked c.output) (flag : (c.work reg).read ≠ Γ.one) :
    (parkedOracleLoop body reg).step A (wrapBody body.program reg c) =
      some ⟨(parkedOracleLoop body reg).program.qstart, c.input, c.work, c.output⟩ := by
  classical
  change c.state = body.program.qhalt at halted
  have ordinary : (parkedOracleLoop body reg).queryState (wrapBody body.program reg c).state =
      false := by simp [wrapBody, halted]
  rw [NatOracleMachine.step_ordinary _ A _ ordinary]
  exact parkedLoop_restart body.program reg halted hi hw ho flag

end RelativizedClasses.CircuitIteration
