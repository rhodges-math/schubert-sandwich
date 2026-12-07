import SchubertSandwich.Permanents.CircuitCookLevinFieldFP
import SchubertSandwich.Permanents.CircuitCookLevinInstruction

/-! # Effective instruction fields

Each control action is read from a fixed finite table. A finite tape
selector then selects the write or movement field.
-/

namespace Permanents

open Complexity

/-- Each instruction field has a unary polynomial-time code. -/
structure CircuitInstructionFn (instruction : List Bool → CircuitInstruction) : Prop where
  /-- The next-state index. -/
  state : UnaryFn fun x => (instruction x).state
  /-- The written symbol index on each tape. -/
  write : ∀ tape, UnaryFn fun x => (instruction x).write tape
  /-- The movement code on each tape. -/
  move : ∀ tape, UnaryFn fun x => (instruction x).move tape

/-- The fixed instruction table is polynomial-time readable. -/
theorem circuitInstructionAt_unary (machine : NTM 1) {index : List Bool → ℕ}
    (hi : UnaryFn index) :
    CircuitInstructionFn (fun x => circuitInstructionAt machine (index x)) := by
  have field (projection : CircuitInstruction → ℕ)
      (hzero : projection ⟨0, fun _ => 0, fun _ => 0⟩ = 0) :
      UnaryFn fun x => projection (circuitInstructionAt machine (index x)) := by
    refine (unary_fixed_table ((circuitInstructionTable machine).map projection) hi).of_eq
      fun x => ?_
    rw [List.getElem?_map, circuitInstructionAt]
    cases (circuitInstructionTable machine)[index x]? with
    | none => exact hzero.symm
    | some _ => rfl
  exact ⟨field _ rfl, fun tape => field (fun i => i.write tape) rfl,
    fun tape => field (fun i => i.move tape) rfl⟩

/-- Pack the state and the scanned symbols into a table address. -/
theorem circuitInstructionIndex_unary {state input work output : List Bool → ℕ}
    (hs : UnaryFn state) (hi : UnaryFn input) (hw : UnaryFn work) (ho : UnaryFn output) :
    UnaryFn fun x => circuitInstructionIndex (state x) (input x) (work x) (output x) :=
  (((ho.add ((UnaryFn.const 4).mul hw)).add ((UnaryFn.const (4 * 4)).mul hi)).add
    ((UnaryFn.const (4 * (4 * 4))).mul hs))

/-- Selection among three effective coordinates is effective. -/
theorem circuitTapeAt_unary {values : List Bool → Fin 3 → ℕ} {tape : List Bool → ℕ}
    (h : ∀ i, UnaryFn fun x => values x i) (ht : UnaryFn tape) :
    UnaryFn fun x => circuitTapeAt (values x) (tape x) :=
  UnaryFn.ite (FPPred.eq ht (UnaryFn.const 0)) (h 0)
    (UnaryFn.ite (FPPred.eq ht (UnaryFn.const 1)) (h 1) (h 2))

/-- Applying an effective movement code to an effective position is effective. -/
theorem circuitMoveAt_unary {position direction : List Bool → ℕ}
    (hp : UnaryFn position) (hd : UnaryFn direction) :
    UnaryFn fun x => circuitMoveAt (position x) (direction x) :=
  UnaryFn.ite (FPPred.eq hd (UnaryFn.const 0)) (hp.sub (UnaryFn.const 1))
    (UnaryFn.ite (FPPred.eq hd (UnaryFn.const 1)) (hp.add (UnaryFn.const 1)) hp)

/-- The condition for retaining the previous cell signal is polynomial-time decidable. -/
theorem circuitPreservesCell_fp {state halted : List Bool → ℕ}
    {heads : List Bool → Fin 3 → ℕ} {fields : List Bool → CircuitSignalFields}
    (hs : UnaryFn state) (hh : UnaryFn halted) (hp : ∀ tape, UnaryFn fun x => heads x tape)
    (hf : CircuitSignalFieldsFn fields) :
    FPPred fun x => circuitPreservesCell (state x) (halted x) (heads x) (fields x) := by
  have hhead := circuitTapeAt_unary hp hf.tape
  exact (FPPred.eq hf.kind (UnaryFn.const 2)).and
    ((FPPred.eq hs hh).or ((FPPred.eq hf.tape (UnaryFn.const 0)).or
      ((FPPred.eq hf.position (UnaryFn.const 0)).or (FPPred.eq hf.position hhead).not)))

/-- A known signal value is a polynomial-time Boolean function of the numerical fields. -/
theorem circuitSignalValue_mem_FP {state halted : List Bool → ℕ}
    {heads : List Bool → Fin 3 → ℕ} {fields : List Bool → CircuitSignalFields}
    {instruction : List Bool → CircuitInstruction}
    (hs : UnaryFn state) (hh : UnaryFn halted)
    (hp : ∀ tape, UnaryFn fun x => heads x tape) (hf : CircuitSignalFieldsFn fields)
    (hi : CircuitInstructionFn instruction) :
    (fun x =>
      [circuitSignalValue (state x) (halted x) (heads x) (instruction x) (fields x)]) ∈ FP := by
  have hhalt := FPPred.eq hs hh
  have hpos := circuitTapeAt_unary hp hf.tape
  have hmove := circuitMoveAt_unary hpos (circuitTapeAt_unary hi.move hf.tape)
  have hstate := FPPred.eq (UnaryFn.ite hhalt hs hi.state) hf.position
  have hhead := FPPred.eq (UnaryFn.ite hhalt hpos hmove) hf.position
  have hcell := FPPred.eq (circuitTapeAt_unary hi.write hf.tape) hf.symbol
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.eq hf.kind (UnaryFn.const 0))
    hstate.flag_mem_FP (FPPred.ite_mem_FP (FPPred.eq hf.kind (UnaryFn.const 1))
      hhead.flag_mem_FP hcell.flag_mem_FP)) ?_
  intro x
  by_cases h0 : (fields x).kind = 0 <;> by_cases h1 : (fields x).kind = 1 <;>
    simp [circuitSignalValue, h0, h1]

end Permanents
