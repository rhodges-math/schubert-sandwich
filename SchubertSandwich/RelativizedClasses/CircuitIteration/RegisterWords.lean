import SchubertSandwich.RelativizedClasses.CircuitIteration.Basic
import SchubertSandwich.Encodings.BitstringLists

/-! # Circuit-orbit instruction and register words -/

namespace RelativizedClasses.CircuitIteration

open Complexity Encodings

/-- The instruction list in layer-major order. -/
def OrbitInstance.gateCodes (ins : OrbitInstance) : List (List Bool) :=
  List.ofFn fun i : Fin (ins.circuit.depth * ins.circuit.width) =>
    let coord := finProdFinEquiv.symm i
    (ins.circuit.gate coord.1 coord.2).code

/-- A self-delimiting circuit description followed by the initial bits and accept index. -/
def OrbitInstance.code (ins : OrbitInstance) : List Bool :=
  pair (pair ins.circuit.dimensions (bitstringListCode ins.gateCodes))
    (pair (List.ofFn ins.start) ins.accept.val.bits)

/-- A fixed-width state word, remaining timer, and accumulated answer. -/
def OrbitRegisters.code {w : ℕ} (reg : OrbitRegisters w) : List Bool :=
  List.ofFn reg.state ++ Nat.toBitsLE (w + 1) reg.remaining.val ++ [reg.hit]

/-- Exactly one state word, one binary timer word, and one answer bit are stored. -/
theorem OrbitRegisters.length_code {w : ℕ} (reg : OrbitRegisters w) :
    reg.code.length = 2 * w + 2 := by
  simp only [OrbitRegisters.code, List.length_append, List.length_ofFn, Nat.length_toBitsLE,
    List.length_singleton]
  omega

/-- The termination flag and answer are the first two bits of the final word. -/
def finalWord (answer : Bool) : List Bool := [true, answer]

end RelativizedClasses.CircuitIteration
