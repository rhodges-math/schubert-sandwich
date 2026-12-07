import SchubertSandwich.RelativizedClasses.NatOracleBranch
import SchubertSandwich.RelativizedClasses.NatOracleTime
import Complexitylib.Models.TuringMachine.Registers

/-! # A Boolean branch with an optional query on a parked work tape -/

namespace RelativizedClasses.NatOracleMachine

open Complexity Complexity.TM

variable {n : ℕ}

private abbrev optionalCheck {prepare yes no : TM n} : (ifTM prepare yes no).Q :=
  .inr (.inl .check)

private abbrev optionalQueryProgram (prepare yes no : TM n) (tape : Fin n) : TM n :=
  let branch := ifTM prepare yes no
  { branch with
    δ := fun q i w o => match q with
      | .inl state =>
        if state = prepare.qhalt then
          allReadBack
            (if w tape = Γ.blank then .inr (.inr (.inr no.qstart)) else optionalCheck) i w o
        else branch.δ q i w o
      | .inr _ => branch.δ q i w o
    δ_right_of_start := by
      intro q i w o
      cases q with
      | inl state =>
        dsimp only
        split
        · exact rightOfStart_allReadBack i w o
        · exact branch.δ_right_of_start (.inl state) i w o
      | inr state => exact branch.δ_right_of_start (.inr state) i w o }

/-- The preparation writes a request, with the empty word leaving the oracle idle.
The yes and no continuations start on the same parked tapes. -/
abbrev optionalQuery (prepare yes no : TM n) (tape : Fin n) : NatOracleMachine n where
  program := optionalQueryProgram prepare yes no tape
  queryTape := tape
  queryState q := match q with
    | .inr (.inl .check) => true
    | _ => false
  afterQuery _ answer :=
    if answer then .inr (.inr (.inl yes.qstart)) else .inr (.inr (.inr no.qstart))

/-- Entering the query state is the preparation's first post-halt transition. -/
theorem optionalQuery_prepareTime (prepare yes no : TM n) (tape : Fin n) (A : Set ℕ)
    {c d : Cfg n prepare.Q} {t : ℕ} (h : prepare.reachesIn t c d) :
    (optionalQuery prepare yes no tape).reachesIn A t (relabelCfg Sum.inl c)
      (relabelCfg Sum.inl d) := by
  induction h with
  | zero => exact .zero
  | @step before next _ _ h _ ih =>
    refine .step ?_ ih
    have alive := state_ne_qhalt_of_step h
    simp only [TM.step, ite_eq_right alive, Option.some.injEq] at h
    subst h
    rw [step_ordinary (optionalQuery prepare yes no tape) A (relabelCfg Sum.inl before) rfl]
    simp only [optionalQuery, optionalQueryProgram, ifTM, relabelCfg, TM.step,
      Sum.inl_ne_inr, ite_false, ite_eq_right alive]

/-- The preparation takes the original step with the preparation tag attached. -/
theorem optionalQuery_prepareStep (prepare yes no : TM n) (tape : Fin n)
    (A : Set ℕ) {c d : Cfg n prepare.Q} (action : prepare.step c = some d) :
    (optionalQuery prepare yes no tape).step A (relabelCfg Sum.inl c) =
      some (relabelCfg Sum.inl d) := by
  have run := optionalQuery_prepareTime prepare yes no tape A (.step action .zero)
  cases run with
  | step step tail =>
    cases tail
    exact step

/-- The selected continuation takes its ordinary step, with the corresponding branch tag. -/
theorem optionalQuery_continueStep (prepare yes no : TM n) (tape : Fin n)
    (A : Set ℕ) (answer : Bool) (c d : Cfg n (if answer then yes else no).Q)
    (h : (if answer then yes else no).step c = some d) :
    (optionalQuery prepare yes no tape).step A (branchCfg prepare yes no answer c) =
      some (branchCfg prepare yes no answer d) := by
  have exactBranch := queryBranch_continueStep prepare yes no tape A answer c d h
  cases answer <;>
    simpa [NatOracleMachine.step, optionalQuery, optionalQueryProgram, optionalCheck, queryBranch,
      branchCfg, relabelCfg, ifTM, TM.step] using exactBranch

/-- On parked tapes, the branch uses one transition to inspect the request and
one more exactly when a membership question is present. -/
theorem optionalQuery_dispatch (prepare yes no : TM n) (tape : Fin n)
    (A : Set ℕ) (c : Cfg n prepare.Q) (halt : prepare.halted c)
    (input : Parked c.input) (work : ∀ i, Parked (c.work i)) (output : Parked c.output)
    (head : (c.work tape).head = 1) (query : List Bool) (written : (c.work tape).HasOutput query) :
    (by
      classical
      let oracle := optionalQuery prepare yes no tape
      let answer := !query.isEmpty && decide (Nat.fromBitsLE query.reverse ∈ A)
      exact oracle.reachesIn A (if query.isEmpty then 1 else 2) (relabelCfg Sum.inl c)
        (branchCfg prepare yes no answer
          ⟨(if answer then yes else no).qstart, c.input, c.work, c.output⟩)) := by
  classical
  let oracle := optionalQuery prepare yes no tape
  let firstCfg : Cfg n oracle.program.Q := ⟨.inl c.state, c.input, c.work, c.output⟩
  let requestedState : oracle.program.Q := if (c.work tape).read = Γ.blank then
    .inr (.inr (.inr no.qstart)) else optionalCheck
  have hhalt : c.state = prepare.qhalt := halt
  have first : oracle.step A firstCfg = some {firstCfg with state := requestedState} := by
    rw [step_ordinary oracle A firstCfg rfl]
    simp only [firstCfg, requestedState, oracle, optionalQuery, optionalQueryProgram, ifTM, TM.step,
      Sum.inl_ne_inr, ite_false, hhalt, ite_true, allReadBack, input.move_idle,
      output.writeAndMove_readBack_idle, (work _).writeAndMove_readBack_idle]
  cases query with
  | nil =>
    have hblank : (c.work tape).read = Γ.blank := by
      simpa only [Tape.read, head, List.length_nil, Nat.zero_add] using written.2
    have hState : requestedState = .inr (.inr (.inr no.qstart)) := ite_eq_left hblank
    rw [hState] at first
    exact .step first .zero
  | cons bit rest =>
    have hfirst : (c.work tape).read = Γ.ofBool bit := by
      have hw : (c.work tape).cells 1 = Γ.ofBool bit := written.1 0 (by simp)
      simpa only [Tape.read, head] using hw
    have nonempty : (c.work tape).read ≠ Γ.blank := by rw [hfirst]; cases bit <;> decide
    have hState : requestedState = optionalCheck := ite_eq_right nonempty
    rw [hState] at first
    let ask : Cfg n oracle.program.Q := {firstCfg with state := optionalCheck}
    have second := oracle.step_query A ask (by simp [ask, oracle, optionalQueryProgram,
      optionalCheck, ifTM]) rfl (bit :: rest) written
    by_cases h : Nat.fromBitsLE (bit :: rest).reverse ∈ A
    · have hq : decide (Nat.fromBitsLE (bit :: rest).reverse ∈ A) = true := decide_eq_true h
      have move := second
      rw [hq] at move
      change oracle.reachesIn A 2 firstCfg (branchCfg prepare yes no
        (decide (Nat.fromBitsLE (bit :: rest).reverse ∈ A)) _)
      rw [hq]
      exact .step (d := ask) first (.step move .zero)
    · have hq : decide (Nat.fromBitsLE (bit :: rest).reverse ∈ A) = false := decide_eq_false h
      have move := second
      rw [hq] at move
      change oracle.reachesIn A 2 firstCfg (branchCfg prepare yes no
        (decide (Nat.fromBitsLE (bit :: rest).reverse ∈ A)) _)
      rw [hq]
      exact .step (d := ask) first (.step move .zero)

/-- When the continuation halts, one ordinary parked transition reaches the branch halt. -/
theorem optionalQuery_exitStep (prepare yes no : TM n) (tape : Fin n) (A : Set ℕ)
    (reply : Bool) (c : Cfg n (if reply then yes else no).Q)
    (halt : (if reply then yes else no).halted c)
    (input : Parked c.input) (work : ∀ i, Parked (c.work i)) (output : Parked c.output) :
    let oracle := optionalQuery prepare yes no tape
    oracle.step A (branchCfg prepare yes no reply c) =
      some ⟨oracle.program.qhalt, c.input, c.work, c.output⟩ := by
  dsimp only
  cases reply
  · have e : c.state = no.qhalt := halt
    rw [step_ordinary (optionalQuery prepare yes no tape) A
      (branchCfg prepare yes no false c) rfl]
    simp only [optionalQuery, optionalQueryProgram, branchCfg, relabelCfg, ifTM, TM.step, e,
      Sum.inr.injEq, Sum.inr_ne_inl, ite_false, ite_true, input.move_idle,
      output.writeAndMove_readBack_idle, (work _).writeAndMove_readBack_idle]
  · have e : c.state = yes.qhalt := halt
    rw [step_ordinary (optionalQuery prepare yes no tape) A
      (branchCfg prepare yes no true c) rfl]
    simp only [optionalQuery, optionalQueryProgram, branchCfg, relabelCfg, ifTM, TM.step, e,
      Sum.inr.injEq, Sum.inr_ne_inl, ite_false, ite_true, input.move_idle,
      output.writeAndMove_readBack_idle, (work _).writeAndMove_readBack_idle]

end RelativizedClasses.NatOracleMachine
