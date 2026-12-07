import SchubertSandwich.Permanents.CircuitCookLevinReadIndex

/-! # A finite instruction table for a fixed verifier

An instruction code gives the next control state, symbols written, and
directions. Reading a transition table never inspects the witness.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

/-- The numerical fields of one machine instruction. -/
structure CircuitInstruction where
  /-- Index of the next control state. -/
  state : ℕ
  /-- Symbols written on the three tapes, with a dummy input-tape entry. -/
  write : Fin 3 → ℕ
  /-- Head directions, in the order left, right and stay. -/
  move : Fin 3 → ℕ

/-- The code of a tape head direction. -/
def circuitDirectionCode : Dir3 → ℕ
  | .left => 0
  | .right => 1
  | .stay => 2

/-- Apply a coded move to its previous position. -/
def circuitMoveAt (position direction : ℕ) : ℕ :=
  if direction = 0 then position - 1 else if direction = 1 then position + 1 else position

/-- The coded move agrees with the tape's three-way motion. -/
theorem circuitMoveAt_direction (position : ℕ) (direction : Dir3) :
    circuitMoveAt position (circuitDirectionCode direction) =
      Tableau.posMove position direction := by
  cases direction <;> rfl

/-- Encode the transition that the fixed verifier takes on the four read fields. -/
noncomputable def circuitInstruction (machine : NTM 1) (state : machine.Q)
    (input work output : Γ) : CircuitInstruction :=
  let delta := machine.δ false state input (fun _ => work) output
  ⟨stateIdx machine delta.1,
    ![0, symIdx (delta.2.1 0).toΓ, symIdx delta.2.2.1.toΓ],
    ![circuitDirectionCode delta.2.2.2.1, circuitDirectionCode (delta.2.2.2.2.1 0),
      circuitDirectionCode delta.2.2.2.2.2]⟩

/-- Complete the symbol tuple to a constant table index. -/
def circuitInstructionIndex (state input work output : ℕ) : ℕ :=
  output + 4 * work + (4 * 4) * input + (4 * (4 * 4)) * state

private noncomputable def circuitInstructionEquiv (machine : NTM 1) :
    machine.Q × Fin 4 × Fin 4 × Fin 4 ≃ Fin (Fintype.card machine.Q * (4 * (4 * 4))) :=
  let reads : Fin 4 × Fin 4 × Fin 4 ≃ Fin (4 * (4 * 4)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  (Equiv.prodCongr (Fintype.equivFin machine.Q) reads).trans finProdFinEquiv

/-- The fixed transition table in numerical index order. -/
noncomputable def circuitInstructionTable (machine : NTM 1) : List CircuitInstruction :=
  List.ofFn fun index =>
    let fields := (circuitInstructionEquiv machine).symm index
    circuitInstruction machine fields.1 (circuitSymbolOfIndex fields.2.1)
      (circuitSymbolOfIndex fields.2.2.1) (circuitSymbolOfIndex fields.2.2.2)

/-- Read a transition from the fixed table, with a zero default outside the range. -/
noncomputable def circuitInstructionAt (machine : NTM 1) (index : ℕ) : CircuitInstruction :=
  (circuitInstructionTable machine)[index]?.getD ⟨0, fun _ => 0, fun _ => 0⟩

/-- The indexed table agrees with the instruction of the verifier. -/
theorem circuitInstructionAt_eq (machine : NTM 1) (state : machine.Q)
    (input work output : Γ) :
    circuitInstructionAt machine
        (circuitInstructionIndex (stateIdx machine state) (symIdx input) (symIdx work)
          (symIdx output)) =
      circuitInstruction machine state input work output := by
  let fields : machine.Q × Fin 4 × Fin 4 × Fin 4 :=
    (state, ⟨symIdx input, symIdx_lt input⟩, ⟨symIdx work, symIdx_lt work⟩,
      ⟨symIdx output, symIdx_lt output⟩)
  let idx := circuitInstructionEquiv machine fields
  have hval : idx.val =
      circuitInstructionIndex (stateIdx machine state) (symIdx input) (symIdx work)
        (symIdx output) := rfl
  have hlt : idx.val < (circuitInstructionTable machine).length := by
    rw [circuitInstructionTable, List.length_ofFn]
    exact idx.isLt
  rw [← hval, circuitInstructionAt, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, circuitInstructionTable, List.getElem_ofFn]
  let decoded := (circuitInstructionEquiv machine).symm idx
  change circuitInstruction machine decoded.1 (circuitSymbolOfIndex decoded.2.1)
    (circuitSymbolOfIndex decoded.2.2.1) (circuitSymbolOfIndex decoded.2.2.2) = _
  have heq : decoded = fields := (circuitInstructionEquiv machine).symm_apply_apply _
  rw [heq]
  simp only [fields, circuitSymbolOfIndex_symIdx]

/-- Read one of the three tape coordinates from its natural-number index. -/
def circuitTapeAt {α : Type*} (fields : Fin 3 → α) (tape : ℕ) : α :=
  if tape = 0 then fields 0 else if tape = 1 then fields 1 else fields 2

/-- The old signal is needed precisely for a cell with no write in this transition. -/
def circuitPreservesCell (state halted : ℕ) (heads : Fin 3 → ℕ)
    (fields : CircuitSignalFields) : Prop :=
  fields.kind = 2 ∧ (state = halted ∨ fields.tape = 0 ∨ fields.position = 0 ∨
    fields.position ≠ circuitTapeAt heads fields.tape)

/-- Whether a coded instruction retains an old cell is decidable. -/
instance circuitPreservesCellDecidable (state halted : ℕ) (heads : Fin 3 → ℕ)
    (fields : CircuitSignalFields) :
    Decidable (circuitPreservesCell state halted heads fields) := by
  unfold circuitPreservesCell
  infer_instance

/-- The new signal value when the current read tuple fixes it. -/
def circuitSignalValue (state halted : ℕ) (heads : Fin 3 → ℕ) (instruction : CircuitInstruction)
    (fields : CircuitSignalFields) : Bool :=
  if fields.kind = 0 then
    decide ((if state = halted then state else instruction.state) = fields.position)
  else if fields.kind = 1 then
    let pos := circuitTapeAt heads fields.tape
    let next := if state = halted then pos else
      circuitMoveAt pos (circuitTapeAt instruction.move fields.tape)
    decide (next = fields.position)
  else
    decide (circuitTapeAt instruction.write fields.tape = fields.symbol)

/-- The numerical transition supplies a constant or leaves the old cell unchanged. -/
def circuitFixedSignal (state halted : ℕ) (heads : Fin 3 → ℕ) (instruction : CircuitInstruction)
    (fields : CircuitSignalFields) : Option Bool :=
  if circuitPreservesCell state halted heads fields then none
  else some (circuitSignalValue state halted heads instruction fields)

end Permanents
