import SchubertSandwich.Permanents.CountingCookLevinMachine
import Mathlib.Tactic.FinCases

/-! # Signals for a deterministic tape configuration

The transition sees just the state, the three head positions and their symbols.
These seven signals identify one read tuple in a bounded configuration.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

/-- The input, work, and output tapes of a one-work-tape configuration. -/
def circuitTape {Q : Type} (cfg : Cfg 1 Q) (tape : Fin 3) : Tape :=
  if tape = 0 then cfg.input else if tape = 1 then cfg.work 0 else cfg.output

/-- A one-hot signal for a state, a head position, or a cell symbol. -/
inductive CircuitSignal (Q : Type) where
  | state (q : Q)
  | head (tape : Fin 3) (position : ℕ)
  | cell (tape : Fin 3) (position : ℕ) (symbol : Γ)

/-- The value of a signal on a concrete configuration. -/
def CircuitSignal.eval {Q : Type} [DecidableEq Q] (cfg : Cfg 1 Q) : CircuitSignal Q → Bool
  | .state q => decide (cfg.state = q)
  | .head tape position => decide ((circuitTape cfg tape).head = position)
  | .cell tape position symbol => decide ((circuitTape cfg tape).cells position = symbol)

/-- The state and scanned symbols at three head positions inside a finite tape window. -/
@[ext]
structure CircuitRead (Q : Type) (width : ℕ) where
  /-- The current control state. -/
  state : Q
  /-- The position of each of the three heads. -/
  position : Fin 3 → Fin width
  /-- The symbol at each head. -/
  symbol : Fin 3 → Γ

/-- The unique read tuple of a configuration whose heads lie within the window. -/
def CircuitRead.ofCfg {Q : Type} {width : ℕ} (cfg : Cfg 1 Q)
    (within : ∀ tape, (circuitTape cfg tape).head < width) : CircuitRead Q width where
  state := cfg.state
  position tape := ⟨(circuitTape cfg tape).head, within tape⟩
  symbol tape := (circuitTape cfg tape).read

/-- The seven signals that must all hold for this read tuple to be active. -/
def CircuitRead.signals {Q : Type} {width : ℕ} (r : CircuitRead Q width) :
    List (CircuitSignal Q) :=
  [.state r.state, .head 0 (r.position 0), .cell 0 (r.position 0) (r.symbol 0),
    .head 1 (r.position 1), .cell 1 (r.position 1) (r.symbol 1),
    .head 2 (r.position 2), .cell 2 (r.position 2) (r.symbol 2)]

/-- Exactly the configuration's own read tuple matches all its current signals. -/
theorem CircuitRead.signals_eval_iff {Q : Type} [DecidableEq Q] {width : ℕ}
    (cfg : Cfg 1 Q) (within : ∀ tape, (circuitTape cfg tape).head < width)
    (r : CircuitRead Q width) :
    r.signals.all (CircuitSignal.eval cfg) = true ↔ r = CircuitRead.ofCfg cfg within := by
  simp only [CircuitRead.signals, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, CircuitSignal.eval, decide_eq_true_eq]
  constructor
  · rintro ⟨hstate, h0, hs0, h1, hs1, h2, hs2⟩
    have hhead (tape : Fin 3) : (circuitTape cfg tape).head = (r.position tape).val := by
      fin_cases tape
      · exact h0
      · exact h1
      · exact h2
    have hsymbol (tape : Fin 3) : (circuitTape cfg tape).cells (r.position tape).val =
        r.symbol tape := by
      fin_cases tape
      · exact hs0
      · exact hs1
      · exact hs2
    apply CircuitRead.ext
    · exact hstate.symm
    · funext tape
      exact Fin.ext (hhead tape).symm
    · funext tape
      exact ((congrArg (circuitTape cfg tape).cells (hhead tape)).trans
        (hsymbol tape)).symm
  · rintro rfl
    simp [CircuitRead.ofCfg, Tape.read]

/-- The indexed fields of a state, head or cell signal. -/
structure CircuitSignalFields where
  /-- State, head and cell have kinds 0, 1 and 2, respectively. -/
  kind : ℕ
  /-- The tape coordinate, or zero for a control state. -/
  tape : ℕ
  /-- A cell position, head position or control-state index. -/
  position : ℕ
  /-- A symbol index, or zero for the other signal kinds. -/
  symbol : ℕ

/-- Extract the four numerical fields of a configuration signal. -/
noncomputable def CircuitSignal.fields (machine : NTM 1) :
    CircuitSignal machine.Q → CircuitSignalFields
  | .state q => ⟨0, 0, stateIdx machine q, 0⟩
  | .head tape position => ⟨1, tape.val, position, 0⟩
  | .cell tape position symbol => ⟨2, tape.val, position, symIdx symbol⟩

end Permanents
