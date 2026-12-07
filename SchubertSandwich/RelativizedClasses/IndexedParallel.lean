import Complexitylib.Models.TuringMachine
import Complexitylib.Encoding.Pairing
import Mathlib.Data.Nat.Size

/-! # Uniform parallel bit computations and indexed readout

A layered circuit receives its literal bits in the first layer. Its connection description
depends on a separate parameter word. A uniformity machine reads that word and the address
of an instruction, without access to the literals. An indexed readout machine has a read-only
literal tape and is asked to compute a single designated output bit.
-/

namespace RelativizedClasses

open Complexity

/-- A Boolean instruction whose arguments are wires from the preceding layer. -/
inductive ParallelBitGate (width : ℕ)
  | constant (value : Bool)
  | copy (source : Fin width)
  | neg (source : Fin width)
  | conj (left right : Fin width)
  | disj (left right : Fin width)

/-- Execute one instruction on the preceding layer. -/
def ParallelBitGate.eval {width : ℕ} (values : Fin width → Bool) : ParallelBitGate width → Bool
  | .constant value => value
  | .copy source => values source
  | .neg source => !(values source)
  | .conj left right => values left && values right
  | .disj left right => values left || values right

/-- Encode an instruction by its three-bit opcode and the little-endian operand indices. -/
def ParallelBitGate.code {width : ℕ} : ParallelBitGate width → List Bool
  | .constant value => [false, false, value]
  | .copy source => [false, true, false] ++ source.val.bits
  | .neg source => [false, true, true] ++ source.val.bits
  | .conj left right => [true, false, false] ++ pair left.val.bits right.val.bits
  | .disj left right => [true, false, true] ++ pair left.val.bits right.val.bits

/-- A synchronous bit computation with fixed width and a bounded-fan-in instruction per wire. -/
structure ParallelBitCircuit where
  /-- The number of literal inputs. -/
  literalCount : ℕ
  /-- The number of result bits. -/
  resultCount : ℕ
  /-- The number of instruction layers after the initial literal layer. -/
  depth : ℕ
  /-- The number of wires in each layer. -/
  width : ℕ
  /-- The input bits occupy the first wires of the initial layer. -/
  literalCount_le : literalCount ≤ width
  /-- The result bits occupy the first wires of the final layer. -/
  resultCount_le : resultCount ≤ width
  /-- The instruction for a wire reads only wires of the preceding layer. -/
  gate : Fin depth → Fin width → ParallelBitGate width

/-- Evaluate the wires in a layer of the parallel computation. -/
def ParallelBitCircuit.layer (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) : ℕ → Fin circuit.width → Bool
  | 0, wire => if h : wire.val < circuit.literalCount then literals ⟨wire.val, h⟩ else false
  | layer + 1, wire =>
    if h : layer < circuit.depth then
      (circuit.gate ⟨layer, h⟩ wire).eval (circuit.layer literals layer)
    else false

/-- Evaluate the designated bit of the final layer. -/
def ParallelBitCircuit.eval (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) (index : Fin circuit.resultCount) : Bool :=
  circuit.layer literals circuit.depth (Fin.castLE circuit.resultCount_le index)

/-- Encode the literal count, result count, depth and width in that order. -/
def ParallelBitCircuit.dimensions (circuit : ParallelBitCircuit) : List Bool :=
  pair circuit.literalCount.bits
    (pair circuit.resultCount.bits (pair circuit.depth.bits circuit.width.bits))

/-- The shape and address lengths that need to fit in one indexed simulation frame. -/
def ParallelBitCircuit.addressSpace (circuit : ParallelBitCircuit) (shapeLength : ℕ) : ℕ :=
  1 + shapeLength + circuit.depth.size + circuit.width.size

/-- The circuit dimensions or the instruction at the given layer and wire. -/
inductive ParallelDescriptionQuery (circuit : ParallelBitCircuit)
  | dimensions
  | instruction (layer : Fin circuit.depth) (wire : Fin circuit.width)

/-- Encode a query with a tag separating dimensions from the two instruction coordinates. -/
def ParallelDescriptionQuery.code {circuit : ParallelBitCircuit} :
    ParallelDescriptionQuery circuit → List Bool
  | .dimensions => [false]
  | .instruction layer wire => true :: pair layer.val.bits wire.val.bits

/-- The description returned by a dimensions or instruction query. -/
def ParallelDescriptionQuery.answer {circuit : ParallelBitCircuit} :
    ParallelDescriptionQuery circuit → List Bool
  | .dimensions => circuit.dimensions
  | .instruction layer wire => (circuit.gate layer wire).code

/-- A family of parallel circuits whose common shape parameters form a binary word. -/
abbrev ParallelBitFamily := List Bool → ParallelBitCircuit

/-- Output and workspace assertions on one input, charging the tape holding the short result. -/
def TranscribesWithin {k : ℕ} (machine : TM k) (input output : List Bool) (space : ℕ) : Prop :=
  (∀ cfg, machine.reaches (machine.initCfg input) cfg →
    cfg.WithinDecisionSpace input.length space) ∧
  ∃ cfg, machine.reaches (machine.initCfg input) cfg ∧ machine.halted cfg ∧
    cfg.output.HasOutput output

/-- A log-space connection description, uniform in the shape and the instruction address. -/
def LogSpaceUniform (family : ParallelBitFamily) : Prop :=
  ∃ (k : ℕ) (machine : TM k) (constant : ℕ), 0 < constant ∧
    ∀ (shape : List Bool) (query : ParallelDescriptionQuery (family shape)),
      TranscribesWithin machine (pair shape query.code) query.answer
        (constant * (family shape).addressSpace shape.length)

/-- Place an output index in the compact prefix and the indexed literals on the read-only suffix. -/
def indexedReadRequest (shape : List Bool) (index : ℕ) (literals : List Bool) : List Bool :=
  pair (pair shape index.bits) literals

/-- A machine computes the specified bit on one input with bounded decision workspace. -/
def DecidesBitWithin {k : ℕ} (machine : TM k) (input : List Bool) (result : Bool)
    (space : ℕ) : Prop :=
  (∀ cfg, machine.reaches (machine.initCfg input) cfg →
    cfg.WithinDecisionSpace input.length space) ∧
  ∃ cfg, machine.reaches (machine.initCfg input) cfg ∧ machine.halted cfg ∧
    cfg.output.cells 1 = Γ.ofBool result

/-- Indexed output using workspace polynomial in the depth and the frame address length. -/
def IndexedParallelReadout (family : ParallelBitFamily) : Prop :=
  ∃ (k : ℕ) (machine : TM k) (constant power : ℕ), 0 < constant ∧
    ∀ (shape : List Bool) (literals : Fin (family shape).literalCount → Bool)
        (index : Fin (family shape).resultCount),
      DecidesBitWithin machine (indexedReadRequest shape index.val (List.ofFn literals))
        ((family shape).eval literals index)
        (constant * (((family shape).depth + 1) * (family shape).addressSpace shape.length) ^
          power)

/-- The indexed parallel-to-space simulation statement for uniform layered bit circuits. -/
def BorodinIndexedSimulation : Prop :=
  ∀ family : ParallelBitFamily, LogSpaceUniform family → IndexedParallelReadout family

end RelativizedClasses
