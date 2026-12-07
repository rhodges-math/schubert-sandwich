import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.IndexedLiteralTape

/-! # A deterministic step driven by one indexed input symbol

The virtual input tape keeps its head address. The other configuration fields are exactly
the original finite control and its writable tapes.
-/

namespace RelativizedClasses

open Complexity

/-- The changing part of a configuration with an immutable input tape. -/
structure VirtualInputCfg (k : ℕ) (State : Type) where
  /-- The machine's current control state. -/
  state : State
  /-- The address of the current input symbol. -/
  inputHead : ℕ
  /-- The work tapes of the simulated machine. -/
  work : Fin k → Tape
  /-- The simulated output tape. -/
  output : Tape

/-- Restore a full configuration by supplying its immutable input symbols. -/
def VirtualInputCfg.toCfg {k : ℕ} {State : Type} (configuration : VirtualInputCfg k State)
    (cells : ℕ → Γ) : Cfg k State :=
  ⟨configuration.state, ⟨configuration.inputHead, cells⟩,
    configuration.work, configuration.output⟩

/-- One transition using an explicitly given input symbol. -/
def VirtualInputCfg.step {k : ℕ} (machine : TM k) (configuration : VirtualInputCfg k machine.Q)
    (symbol : Γ) : Option (VirtualInputCfg k machine.Q) :=
  if configuration.state = machine.qhalt then none
  else
    let (next, writes, output, inputDir, directions, outputDir) :=
      machine.δ configuration.state symbol (fun i => (configuration.work i).read)
        configuration.output.read
    some ⟨next, ((Tape.mk configuration.inputHead (fun _ => .blank)).move inputDir).head,
      fun i => (configuration.work i).writeAndMove (writes i) (directions i),
      configuration.output.writeAndMove output outputDir⟩

/-- Updating an input head has no dependence on the input tape's other symbols. -/
private theorem tape_head_move_eq (head : ℕ) (cells₁ cells₂ : ℕ → Γ) (direction : Dir3) :
    ((Tape.mk head cells₁).move direction).head = ((Tape.mk head cells₂).move direction).head := by
  cases direction <;> rfl

/-- The virtual step is exactly the machine step once the given bits form the input tape. -/
theorem VirtualInputCfg.step_eq {k : ℕ} (machine : TM k)
    (configuration : VirtualInputCfg k machine.Q) (cells : ℕ → Γ) :
    (configuration.step machine (cells configuration.inputHead)).map (fun c => c.toCfg cells) =
      machine.step (configuration.toCfg cells) := by
  by_cases halted : configuration.state = machine.qhalt
  · have hcfg : (configuration.toCfg cells).state = machine.qhalt := halted
    rw [TM.step, ite_eq_left hcfg]
    simp only [step, halted, ite_true, Option.map_none]
  · have hcfg : (configuration.toCfg cells).state ≠ machine.qhalt := halted
    rw [TM.step, ite_eq_right hcfg]
    simp only [step, toCfg, Tape.read, ite_eq_right halted, Option.map_some]
    congr 2
    apply Tape.ext
    · exact tape_head_move_eq _ _ _ _
    · simp only [Tape.move_cells]

/-- The initial virtual configuration differs from a standard one only in the input contents. -/
def VirtualInputCfg.init {k : ℕ} (machine : TM k) : VirtualInputCfg k machine.Q :=
  ⟨machine.qstart, 0, fun _ => Tape.init [], Tape.init []⟩

/-- The corresponding initialized input cells give the standard initial configuration. -/
theorem VirtualInputCfg.toCfg_init {k : ℕ} (machine : TM k) (data : List Bool) :
    (VirtualInputCfg.init machine).toCfg (Tape.init (data.map Γ.ofBool)).cells =
      machine.initCfg data := rfl

/-- Reachability with a fixed source for the indexed input symbols. -/
def VirtualInputCfg.reaches {k : ℕ} (machine : TM k) (cells : ℕ → Γ) :
    VirtualInputCfg k machine.Q → VirtualInputCfg k machine.Q → Prop :=
  Relation.ReflTransGen fun old new => old.step machine (cells old.inputHead) = some new

/-- A virtual run reads the same symbols and performs the same transitions as the original run. -/
theorem VirtualInputCfg.reaches_toCfg {k : ℕ} {machine : TM k} {cells : ℕ → Γ}
    {start finish : VirtualInputCfg k machine.Q} (trace : reaches machine cells start finish) :
    machine.reaches (start.toCfg cells) (finish.toCfg cells) := by
  induction trace with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ localStep ih =>
    apply ih.tail
    unfold TM.stepRel
    simp only [← VirtualInputCfg.step_eq, localStep, Option.map_some]

/-- The virtual index's binary width is bounded even when the computed literal block is long. -/
theorem VirtualInputCfg.inputHead_size_le {k : ℕ} {State : Type}
    {configuration : VirtualInputCfg k State} {cells : ℕ → Γ} {length space : ℕ}
    (charge : (configuration.toCfg cells).WithinDecisionSpace length space) :
    configuration.inputHead.size ≤ (length + space + 1).size :=
  Nat.size_le_size charge.1.2

end RelativizedClasses
