import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualInputSimulation
import SchubertSandwich.RelativizedClasses.CircuitIteration

/-! # Virtual input symbols and the bounded-window transition circuit -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- An auxiliary input window with three positions for the transition direction. -/
def singleSymbolTape (symbol : Γ) : Tape :=
  ⟨1, fun i => if i = 1 then symbol else if i = 0 then Γ.start else Γ.blank⟩

/-- The simulated transition reads the designated virtual input symbol. -/
theorem singleSymbolTape_read (symbol : Γ) : (singleSymbolTape symbol).read = symbol := by
  simp [singleSymbolTape, Tape.read]

/-- A source configuration can use the small window for its immutable input. -/
def VirtualInputCfg.withInputTape {k : ℕ} {State : Type}
    (cfg : VirtualInputCfg k State) (input : Tape) : Cfg k State :=
  ⟨cfg.state, input, cfg.work, cfg.output⟩

/-- The same work-state fields, read with a single virtual symbol under the input head. -/
def VirtualInputCfg.withSymbol {k : ℕ} {State : Type}
    (cfg : VirtualInputCfg k State) (symbol : Γ) : Cfg k State :=
  cfg.withInputTape (singleSymbolTape symbol)

/-- Three real tape positions identify the direction of the virtual head move. -/
def smallHeadDirection (h : ℕ) : Dir3 :=
  if h = 0 then .left else if h = 2 then .right else .stay

/-- The local observation is sufficient to recover the input direction. -/
theorem smallHeadDirection_move (symbol : Γ) (dir : Dir3) :
    smallHeadDirection ((singleSymbolTape symbol).move dir).head = dir := by
  cases dir <;> rfl

/-- A write to the output and work tapes uses the same rule regardless of the input encoding. -/
theorem VirtualInputCfg.singleSymbol_step {k : ℕ} (machine : TM k)
    (old new : VirtualInputCfg k machine.Q) (symbol : Γ) (hstep : old.step machine symbol
      = some new) :
    let after := windowAdvance machine (old.withSymbol symbol)
    after = new.withInputTape after.input ∧
      moveAddress (smallHeadDirection after.input.head) old.inputHead = new.inputHead := by
  unfold VirtualInputCfg.step at hstep
  by_cases hhalt : old.state = machine.qhalt
  · simp [hhalt] at hstep
  rw [ite_eq_right hhalt] at hstep
  rcases ht : machine.δ old.state symbol (fun i => (old.work i).read) old.output.read with
    ⟨state, workWrite, outputWrite, inputMove, workMove, outputMove⟩
  rw [ht] at hstep
  simp only [Option.some.injEq] at hstep
  subst new
  have hread : (old.withSymbol symbol).input.read = symbol := singleSymbolTape_read symbol
  have hs : (old.withSymbol symbol).state ≠ machine.qhalt := hhalt
  have htr : machine.δ (old.withSymbol symbol).state (old.withSymbol symbol).input.read
      (fun i => ((old.withSymbol symbol).work i).read) (old.withSymbol symbol).output.read =
      (state, workWrite, outputWrite, inputMove, workMove, outputMove) := by
    rw [hread]
    exact ht
  simp only [windowAdvance, TM.step, ite_eq_right hs, htr, Option.getD_some]
  refine ⟨rfl, ?_⟩
  change moveAddress (smallHeadDirection ((singleSymbolTape symbol).move inputMove).head)
    old.inputHead = _
  rw [smallHeadDirection_move]
  cases inputMove <;> rfl

end RelativizedClasses
