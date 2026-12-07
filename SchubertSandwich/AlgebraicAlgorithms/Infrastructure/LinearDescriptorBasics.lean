import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootMachine
import Complexitylib.Models.TuringMachine.Composition
import Complexitylib.Models.TuringMachine.Composition.PairWithInput

/-! # Linear-time packed functions as connection writers -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A packed function has a deterministic machine with a linear time bound. -/
def LinearTimeWord (f : List Bool → List Bool) : Prop :=
  ∃ (tapes : ℕ) (machine : TM tapes) (factor : ℕ), 0 < factor ∧
    machine.ComputesInTime f (fun n => factor * (n + 1))

/-- A machine without work tapes has a unique work frame. -/
theorem zeroWorkFrame_eq (a b : Fin 0 → Tape) : a = b :=
  funext fun i => Fin.elim0 i

/-- Increasing the workspace allowance retains the same final output. -/
theorem TranscribesWithin.mono {k : ℕ} {M : TM k} {word answer : List Bool} {a b : ℕ}
    (run : TranscribesWithin M word answer a) (enough : a ≤ b) :
    TranscribesWithin M word answer b :=
  ⟨fun cfg reached => decisionWindow_mono (run.1 cfg reached) enough, run.2⟩

/-- A directory request fits in a constant multiple of one parallel frame. -/
theorem ParallelDescriptionQuery.packet_length_le {circuit : ParallelBitCircuit}
    (shape : List Bool) (query : ParallelDescriptionQuery circuit) :
    (pair shape query.code).length + 1 ≤ 6 * circuit.addressSpace shape.length := by
  cases query with
  | dimensions =>
    simp only [ParallelDescriptionQuery.code, pair_length, List.length_cons, List.length_nil,
      ParallelBitCircuit.addressSpace]
    omega
  | instruction layer wire =>
    have hLayer := Nat.size_le_size layer.isLt.le
    have hWire := Nat.size_le_size wire.isLt.le
    simp only [ParallelDescriptionQuery.code, pair_length, List.length_cons,
      ParallelBitCircuit.addressSpace]
    simp only [Nat.size_eq_bits_len] at hLayer hWire ⊢
    omega

end RelativizedClasses
