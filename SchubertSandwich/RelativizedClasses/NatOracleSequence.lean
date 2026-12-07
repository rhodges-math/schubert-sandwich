import SchubertSandwich.RelativizedClasses.NatOracleTime
import Complexitylib.Models.TuringMachine.Combinators.Internal.Seq

/-! # Composition of an ordinary initialization and an oracle program -/

namespace RelativizedClasses.NatOracleMachine

open Complexity Complexity.TM

variable {n : ℕ}

/-- Run a normal-machine routine before entering an oracle-machine routine. -/
abbrev prepend (prep : TM n) (body : NatOracleMachine n) : NatOracleMachine n where
  program := seqTM prep body.program
  queryTape := body.queryTape
  queryState := Sum.elim (fun _ => false) body.queryState
  afterQuery := fun q answer => match q with
    | .inl state => .inl state
    | .inr state => .inr (body.afterQuery state answer)

/-- An initialization configuration is embedded with the initialization phase tag. -/
abbrev prependInitCfg (prep : TM n) (body : NatOracleMachine n) (c : Cfg n prep.Q) :
    Cfg n (prepend prep body).program.Q := ⟨.inl c.state, c.input, c.work, c.output⟩

/-- A body configuration is embedded with the body phase tag. -/
abbrev prependBodyCfg (prep : TM n) (body : NatOracleMachine n) (c : Cfg n body.program.Q) :
    Cfg n (prepend prep body).program.Q := ⟨.inr c.state, c.input, c.work, c.output⟩

/-- At the seam, the inherited machine moves the tape heads off the left markers. -/
theorem prepend_transition (prep : TM n) (body : NatOracleMachine n) (A : Set ℕ)
    {c : Cfg n prep.Q} (halted : prep.halted c) :
    (prepend prep body).step A (prependInitCfg prep body c) =
      some (prependBodyCfg prep body
        ⟨body.program.qstart, transitionInput c.input, fun i => transitionTape (c.work i),
          transitionTape c.output⟩) := by
  rw [step_ordinary (prepend prep body) A (prependInitCfg prep body c) rfl]
  exact seqTM_transition_step _ _ halted

/-- The embedding in the second phase preserves ordinary steps and oracle replies alike. -/
theorem prepend_bodyStep (prep : TM n) (body : NatOracleMachine n) (A : Set ℕ)
    {c d : Cfg n body.program.Q} (h : body.step A c = some d) :
    (prepend prep body).step A (prependBodyCfg prep body c) =
      some (prependBodyCfg prep body d) := by
  classical
  have alive : c.state ≠ body.program.qhalt := by
    intro halt
    have stop : body.step A c = none := step_halted halt
    rw [stop] at h
    cases h
  by_cases asks : body.queryState c.state = true
  · unfold NatOracleMachine.step at h ⊢
    have active : (prependBodyCfg prep body c).state ≠ (prepend prep body).program.qhalt :=
      Sum.inr_injective.ne alive
    rw [ite_eq_right alive, ite_eq_left asks] at h
    have query : (prepend prep body).queryState (prependBodyCfg prep body c).state = true := asks
    rw [ite_eq_right active, ite_eq_left query, ← Option.some.inj h]
  · have ordinary : body.queryState c.state = false := Bool.eq_false_iff.mpr asks
    rw [step_ordinary _ A _ ordinary] at h
    rw [step_ordinary (prepend prep body) A (prependBodyCfg prep body c) ordinary]
    exact seqTM_phase2_step _ _ h

end RelativizedClasses.NatOracleMachine
