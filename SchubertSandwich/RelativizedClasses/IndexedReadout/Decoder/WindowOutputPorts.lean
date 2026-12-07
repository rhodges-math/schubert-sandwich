import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.HardwiredTapeCells

/-! # The initial ordinary circuit for a fixed prefix and a free address -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Each initial gate is an input coordinate or a known constant. -/
noncomputable def windowInitialOracleGate {k : ℕ} (M : TM k) (width arity : ℕ)
    (fixed : List Bool) (i : Fin (windowStateWidth k (Fintype.card M.Q) width)) :
    OracleGate arity i.val :=
  let port := (windowPortEquiv k (Fintype.card M.Q) width).symm i
  match variableWindowPort fixed.length arity port with
  | some j => .input j
  | none => .constant (windowPortValue M (M.initCfg (fixed ++ List.replicate arity false))
    width port)

/-- The initial row has one port per encoded bit, including the padded tape cells. -/
noncomputable def windowInitialOraclePorts {k : ℕ} (M : TM k) (width arity : ℕ)
    (fixed : List Bool) : OraclePorts arity (windowStateWidth k (Fintype.card M.Q) width) where
  circuit := {
    gateCount := windowStateWidth k (Fintype.card M.Q) width
    gate := windowInitialOracleGate M width arity fixed
    output := ⟨0, by unfold windowStateWidth; omega⟩ }
  output := id

/-- The initial circuit reproduces the tape row with the prefix hardwired. -/
theorem windowInitialOraclePorts_value {k : ℕ} (M : TM k) (width arity : ℕ) (fixed : List Bool)
    (Q : Language) (input : Fin arity → Bool) :
    (windowInitialOraclePorts M width arity fixed).value Q input =
      windowStateWires M (M.initCfg (fixed ++ List.ofFn input)) width := by
  funext i
  unfold OraclePorts.value windowStateWires windowInitialOraclePorts
  let port := (windowPortEquiv k (Fintype.card M.Q) width).symm i
  rw [OracleCircuit.evalGate.eq_def, variableWindowPort_spec M fixed input]
  dsimp only [windowInitialOracleGate, id]
  cases variableWindowPort fixed.length arity port <;> rfl

/-- Produce the entire fixed-width row at a specified time using one sequence of shared gates. -/
noncomputable def windowOutputOraclePorts {k : ℕ} (M : TM k) (width arity time : ℕ)
    (fixed : List Bool) : OraclePorts arity (windowStateWidth k (Fintype.card M.Q) width) :=
  (windowInitialOraclePorts M width arity fixed).parallelRepeat (windowCircuit M width)
    (by
      change 0 < dnfWidth _ _
      unfold dnfWidth dnfScratchBase
      omega) rfl time

/-- The row read from these ports is the bounded deterministic orbit. -/
theorem windowOutputOraclePorts_value {k : ℕ} (M : TM k) (width arity time : ℕ)
    (fixed : List Bool) (Q : Language) (input : Fin arity → Bool) :
    (windowOutputOraclePorts M width arity time fixed).value Q input =
      let ins := windowOrbitInstance M width (fixed ++ List.ofFn input)
      ins.next^[time] ins.start := by
  let transition := windowCircuit M width
  let initial := windowInitialOraclePorts M width arity fixed
  have hwidth : 0 < transition.width := by
    change 0 < dnfWidth _ _
    unfold dnfWidth dnfScratchBase
    omega
  have hcount : transition.resultCount = transition.literalCount := rfl
  have h := OraclePorts.parallelRepeat_value transition hwidth hcount initial Q input time
  change _ = (fun row j => transition.eval row (Fin.cast hcount.symm j))^[time]
    ((windowInitialOraclePorts M width arity fixed).value Q input) at h
  rw [windowInitialOraclePorts_value] at h
  exact h

end RelativizedClasses
