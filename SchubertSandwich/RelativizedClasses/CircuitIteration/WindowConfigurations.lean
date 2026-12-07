import SchubertSandwich.RelativizedClasses.DeterministicTableau
import Complexitylib.Models.TuringMachine.UTM.Encoding
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Boolean state words for bounded Turing computations

The decision verdict is followed by a one-hot control state. Each tape cell has one head bit
and two symbol bits. The state word includes the read-only input symbols, which the successor
preserves.
-/

namespace RelativizedClasses

open Complexity

/-- Number work tapes first, followed by the input and output tapes. -/
def finiteTapeOf {k : ℕ} {State : Type} (config : Cfg k State)
    (tape : Fin (k + 2)) : Tape :=
  if isWork : tape.val < k then config.work ⟨tape.val, isWork⟩
  else if tape.val = k then config.input
  else config.output

/-- The bit width of an encoded finite configuration window. -/
def windowStateWidth (tapes states width : ℕ) : ℕ :=
  1 + (states + (tapes + 2) * width * 3)

/-- The verdict, control wires, and tape-cell wires in a finite configuration word. -/
abbrev WindowPort (tapes states width : ℕ) :=
  Fin 1 ⊕ (Fin states ⊕ ((Fin (tapes + 2) × Fin width) × Fin 3))

/-- Order the ports with verdict first, then control, then tapes, cells, and their three bits. -/
def windowPortEquiv (tapes states width : ℕ) :
    WindowPort tapes states width ≃ Fin (windowStateWidth tapes states width) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 3))).trans finProdFinEquiv)).trans
    finSumFinEquiv)).trans finSumFinEquiv

/-- One of the two bits encoding a tape symbol. -/
def tapeSymbolBit (symbol : Γ) (bit : Fin 2) : Bool :=
  symbol.encode[bit.val]?.getD false

/-- Read the verdict, a one-hot control bit, or a head or symbol bit of a named cell. -/
noncomputable def windowPortValue {k : ℕ} (machine : TM k) (config : Cfg k machine.Q)
    (width : ℕ) : WindowPort k (Fintype.card machine.Q) width → Bool
  | .inl _ => decide (machine.halted config ∧ config.output.cells 1 = Γ.one)
  | .inr (.inl i) => decide (machine.stateEquiv config.state = i)
  | .inr (.inr ((tape, cell), bit)) =>
    if headBit : bit.val = 0 then decide ((finiteTapeOf config tape).head = cell.val)
    else tapeSymbolBit ((finiteTapeOf config tape).cells cell.val)
      ⟨bit.val - 1, by have bounded := bit.isLt; omega⟩

/-- The Boolean value at every wire of a bounded configuration. -/
noncomputable def windowStateWires {k : ℕ} (machine : TM k)
    (config : Cfg k machine.Q) (width : ℕ) :
    Fin (windowStateWidth k (Fintype.card machine.Q) width) → Bool :=
  fun i => windowPortValue machine config width
    ((windowPortEquiv k (Fintype.card machine.Q) width).symm i)

/-- A configuration's first bit records acceptance, followed by its state and tape windows. -/
noncomputable def windowStateBits {k : ℕ} (machine : TM k)
    (config : Cfg k machine.Q) (width : ℕ) : List Bool :=
  List.ofFn (windowStateWires machine config width)

/-- The configuration bit width depends only on the space window and fixed machine. -/
theorem windowStateBits_length {k : ℕ} (machine : TM k)
    (config : Cfg k machine.Q) (width : ℕ) :
    (windowStateBits machine config width).length =
      windowStateWidth k (Fintype.card machine.Q) width := by
  exact List.length_ofFn

end RelativizedClasses
