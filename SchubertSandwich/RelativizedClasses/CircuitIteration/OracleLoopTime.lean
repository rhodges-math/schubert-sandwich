import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleLoop
import SchubertSandwich.RelativizedClasses.NatOracleTime

/-! # Workspace bounds for a finite sequence of parked oracle rounds -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

/-- After the final round the ordinary two-step finish writes the Boolean verdict. -/
theorem parkedOracleLoop_finish {n : ℕ} (body : NatOracleMachine n) (reg : Fin n) (A : Set ℕ)
    {c : Cfg n body.program.Q} (halt : body.program.halted c) (hi : Parked c.input)
    (hw : ∀ j, Parked (c.work j)) (ho : Parked c.output) (hhead : (c.work reg).head = 1)
    (hout : c.output.head = 1) (hflag : (c.work reg).read = Γ.one)
    (answer : Bool) (hresult : (c.work reg).cells 2 = Γ.ofBool answer) :
    let loop := parkedOracleLoop body reg
    ∃ d, loop.reachesIn A 2 (wrapBody body.program reg c) d ∧ loop.program.halted d ∧
      d.output.cells 1 = Γ.ofBool answer := by
  classical
  obtain ⟨d, run, halted, output⟩ :=
    parkedLoop_finish body.program reg halt hi hw ho hhead hout hflag answer hresult
  change c.state = body.program.qhalt at halt
  let loop := parkedOracleLoop body reg
  let moveAnswer (j : Fin n) := if j = reg then (c.work j).move Dir3.right else c.work j
  let middle : Cfg n loop.program.Q := ⟨Sum.inr false, c.input, moveAnswer, c.output⟩
  have first : loop.program.step (wrapBody body.program reg c) = some middle := by
    simp only [TM.step, wrapBody, parkedLoopTM, loop, reduceCtorEq, ↓reduceIte, halt,
      ite_eq_left hflag, middle, hi.move_idle, ho.writeAndMove_readBack_idle]
    congr 2
    funext j
    by_cases hj : j = reg
    · simp only [hj, ite_true, moveAnswer, Tape.writeAndMove,
        write_readBack _ (hw reg).read_ne_start]
    · simp only [moveAnswer, ite_eq_right hj, (hw j).writeAndMove_readBack_idle]
  cases run with
  | step runStep tail =>
    have eq := Option.some.inj (runStep.symm.trans first)
    subst eq
    cases tail with
    | step lastStep tail =>
      cases tail
      have ordinary : loop.queryState (wrapBody body.program reg c).state = false := by
        simp [loop, wrapBody, halt]
      refine ⟨d, .step (d := middle) ?_ (.step ?_ .zero), halted, output⟩
      · rwa [NatOracleMachine.step_ordinary _ A _ ordinary]
      · rwa [NatOracleMachine.step_ordinary _ A _ (show loop.queryState middle.state = false
          from rfl)]

end RelativizedClasses.CircuitIteration
