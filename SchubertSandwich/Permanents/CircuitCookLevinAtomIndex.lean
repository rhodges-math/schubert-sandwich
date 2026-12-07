import SchubertSandwich.Permanents.CircuitCookLevinFieldFP
import SchubertSandwich.Permanents.CircuitCookLevinInstructionFP

/-! # Arithmetic access to a term input wire

The first seven columns name the control state and heads and their read
symbols. The last column names a constant or the previous target signal.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

/-- The signal named by one column of a read tuple, before any constant replacement. -/
def circuitReadAtomFields (state : ℕ) (heads symbols : Fin 3 → ℕ)
    (target : CircuitSignalFields) (column : ℕ) : CircuitSignalFields :=
  if column = 0 then ⟨0, 0, state, 0⟩
  else if column = 1 then ⟨1, 0, heads 0, 0⟩
  else if column = 2 then ⟨2, 0, heads 0, symbols 0⟩
  else if column = 3 then ⟨1, 1, heads 1, 0⟩
  else if column = 4 then ⟨2, 1, heads 1, symbols 1⟩
  else if column = 5 then ⟨1, 2, heads 2, 0⟩
  else if column = 6 then ⟨2, 2, heads 2, symbols 2⟩
  else target

/-- The shared positive wire for a specified constant. -/
def circuitConstantWire (inputs : ℕ) (bit : Bool) : Lit :=
  if bit then circuitTrueWire inputs else circuitFalseWire inputs

/-- Arithmetic address of one term input in a fixed transition block. -/
noncomputable def circuitReadAtomWire (machine : NTM 1)
    (positions inputs step target row column : ℕ) : Lit :=
  let state := circuitReadStateCode positions row
  let heads := circuitReadPositionCode positions row
  let symbols := circuitReadSymbolCode positions row
  let fields := circuitSignalFieldsAt (Fintype.card machine.Q) positions target
  let halted := stateIdx machine machine.qhalt
  let instruction := circuitInstructionAt machine
    (circuitInstructionIndex state (symbols 0) (symbols 1) (symbols 2))
  if column = 7 ∧ ¬ circuitPreservesCell state halted heads fields then
    circuitConstantWire inputs (circuitSignalValue state halted heads instruction fields)
  else
    let slot := (circuitReadAtomFields state heads symbols fields column).index
      (Fintype.card machine.Q) positions
    circuitRunWireAt machine positions inputs step slot

private theorem circuitReadAtomWire_fields (machine : NTM 1)
    (positions inputs step : ℕ) (r : CircuitRead machine.Q positions)
    (signal : CircuitSignal machine.Q) (hs : signal.inWindow positions) (col : Fin 8) :
    let state := stateIdx machine r.state
    let heads := fun tape => (r.position tape).val
    let symbols := fun tape => symIdx (r.symbol tape)
    let fields := signal.fields machine
    let halted := stateIdx machine machine.qhalt
    let instruction := circuitInstruction machine r.state (r.symbol 0) (r.symbol 1) (r.symbol 2)
    (if col.val = 7 ∧ ¬ circuitPreservesCell state halted heads fields then
      circuitConstantWire inputs (circuitSignalValue state halted heads instruction fields)
    else
      circuitRunWireAt machine positions inputs step
        ((circuitReadAtomFields state heads symbols fields col.val).index
          (Fintype.card machine.Q) positions)) =
      CircuitAtom.wire (circuitTrueWire inputs) (circuitFalseWire inputs)
        (fun s => circuitRunWire machine positions inputs s step)
        (r.atom machine false signal col) := by
  fin_cases col
  · exact circuitRunWireAt_eq machine positions inputs step (.state r.state) trivial
  · exact circuitRunWireAt_eq machine positions inputs step
      (.head 0 (r.position 0)) (r.position 0).isLt
  · exact circuitRunWireAt_eq machine positions inputs step
      (.cell 0 (r.position 0) (r.symbol 0)) (r.position 0).isLt
  · exact circuitRunWireAt_eq machine positions inputs step
      (.head 1 (r.position 1)) (r.position 1).isLt
  · exact circuitRunWireAt_eq machine positions inputs step
      (.cell 1 (r.position 1) (r.symbol 1)) (r.position 1).isLt
  · exact circuitRunWireAt_eq machine positions inputs step
      (.head 2 (r.position 2)) (r.position 2).isLt
  · exact circuitRunWireAt_eq machine positions inputs step
      (.cell 2 (r.position 2) (r.symbol 2)) (r.position 2).isLt
  · let state := stateIdx machine r.state
    let halted := stateIdx machine machine.qhalt
    let heads := fun tape => (r.position tape).val
    let instruction := circuitInstruction machine r.state (r.symbol 0) (r.symbol 1) (r.symbol 2)
    let fields := signal.fields machine
    let keeps := circuitPreservesCell state halted heads fields
    let val := circuitSignalValue state halted heads instruction fields
    change (if 7 = 7 ∧ ¬ keeps then circuitConstantWire inputs val else
        circuitRunWireAt machine positions inputs step
          (fields.index (Fintype.card machine.Q) positions)) =
      CircuitAtom.wire (circuitTrueWire inputs) (circuitFalseWire inputs)
        (fun s => circuitRunWire machine positions inputs s step)
        (match r.fixedSignal machine false signal with
        | some bit => Sum.inl bit
        | none => Sum.inr signal)
    have hfix : r.fixedSignal machine false signal = if keeps then none else some val :=
      r.fixedSignal_fields machine signal
    rw [hfix]
    by_cases hk : keeps
    · simp [hk, CircuitAtom.wire]
      exact circuitRunWireAt_eq machine positions inputs step signal hs
    · simp [hk, CircuitAtom.wire, circuitConstantWire]

/-- The arithmetic address selects the same wire as the compiled formula. -/
theorem circuitReadAtomWire_eq (machine : NTM 1) (positions inputs step : ℕ)
    (target : Fin (circuitSignalCount machine positions))
    (row : Fin (circuitReadCount machine positions)) (col : Fin 8) :
    circuitReadAtomWire machine positions inputs step target.val row.val col.val =
      CircuitAtom.wire (circuitTrueWire inputs) (circuitFalseWire inputs)
        (fun s => circuitRunWire machine positions inputs s step)
        ((circuitReadOfIndex machine positions row).atom machine false
          (circuitSignalOfIndex machine positions target) col) := by
  let r := circuitReadOfIndex machine positions row
  have hs : circuitReadStateCode positions row.val = stateIdx machine r.state :=
    (circuitReadOfIndex_state machine positions row).symm
  have hp : circuitReadPositionCode positions row.val = fun tape => (r.position tape).val :=
    funext fun tape => (circuitReadOfIndex_position machine positions row tape).symm
  have hb : circuitReadSymbolCode positions row.val = fun tape => symIdx (r.symbol tape) :=
    funext fun tape => (circuitReadOfIndex_symbol machine positions row tape).symm
  dsimp only [circuitReadAtomWire]
  rw [hs, hp, hb, ← circuitSignalOfIndex_fields machine positions target, circuitInstructionAt_eq]
  exact circuitReadAtomWire_fields machine positions inputs step r
    (circuitSignalOfIndex machine positions target)
    (circuitSignalOfIndex_inWindow machine positions target) col

private theorem circuitReadAtomFields_unary {state column : List Bool → ℕ}
    {heads symbols : List Bool → Fin 3 → ℕ} {target : List Bool → CircuitSignalFields}
    (hs : UnaryFn state) (hc : UnaryFn column)
    (hp : ∀ tape, UnaryFn fun x => heads x tape)
    (hw : ∀ tape, UnaryFn fun x => symbols x tape)
    (ht : CircuitSignalFieldsFn target) :
    CircuitSignalFieldsFn fun x => circuitReadAtomFields (state x) (heads x) (symbols x)
      (target x) (column x) := by
  let c := UnaryFn.const
  let test n := FPPred.eq hc (c n)
  exact CircuitSignalFieldsFn.ite (test 0) ⟨c 0, c 0, hs, c 0⟩
    (CircuitSignalFieldsFn.ite (test 1) ⟨c 1, c 0, hp 0, c 0⟩
      (CircuitSignalFieldsFn.ite (test 2) ⟨c 2, c 0, hp 0, hw 0⟩
        (CircuitSignalFieldsFn.ite (test 3) ⟨c 1, c 1, hp 1, c 0⟩
          (CircuitSignalFieldsFn.ite (test 4) ⟨c 2, c 1, hp 1, hw 1⟩
            (CircuitSignalFieldsFn.ite (test 5) ⟨c 1, c 2, hp 2, c 0⟩
              (CircuitSignalFieldsFn.ite (test 6) ⟨c 2, c 2, hp 2, hw 2⟩ ht))))))

/-- An effective bit selects one of the two constant wires in polynomial time. -/
theorem circuitConstantWire_mem_FP {inputs : List Bool → ℕ} {bit : List Bool → Bool}
    (hi : UnaryFn inputs) (hb : (fun x => [bit x]) ∈ FP) :
    LiteralFn fun x => circuitConstantWire (inputs x) (bit x) :=
  LiteralFn.ite (FPPred.of_flag hb) (LiteralFn.mkIndex true hi)
    (LiteralFn.mkIndex true (hi.add (UnaryFn.const 1)))

/-- The selected formula-input wire has a polynomial-time code. -/
theorem circuitReadAtomWire_mem_FP (machine : NTM 1)
    {positions inputs step target row column : List Bool → ℕ}
    (hp : UnaryFn positions) (hw : UnaryFn inputs) (ht : UnaryFn step)
    (hs : UnaryFn target) (hr : UnaryFn row) (hc : UnaryFn column) :
    LiteralFn fun x => circuitReadAtomWire machine
      (positions x) (inputs x) (step x) (target x) (row x) (column x) := by
  let states := UnaryFn.const (Fintype.card machine.Q)
  let halted := UnaryFn.const (stateIdx machine machine.qhalt)
  have hstate := circuitReadStateCode_unary hp hr
  have hheads := circuitReadPositionCode_unary hp hr
  have hsymbols := circuitReadSymbolCode_unary hp hr
  have htarget := circuitSignalFieldsAt_unary states hp hs
  have hindex := circuitInstructionIndex_unary hstate (hsymbols 0) (hsymbols 1) (hsymbols 2)
  have hinstruction := circuitInstructionAt_unary machine hindex
  have hkeep := circuitPreservesCell_fp hstate halted hheads htarget
  have hbit := circuitSignalValue_mem_FP hstate halted hheads htarget hinstruction
  have hslot :=
    (circuitReadAtomFields_unary hstate hc hheads hsymbols htarget).index_unary states hp
  exact LiteralFn.ite ((FPPred.eq hc (UnaryFn.const 7)).and hkeep.not)
    (circuitConstantWire_mem_FP hw hbit) (circuitRunWireAt_mem_FP machine hp hw ht hslot)

end Permanents
