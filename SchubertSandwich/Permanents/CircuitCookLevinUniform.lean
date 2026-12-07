import SchubertSandwich.Permanents.CircuitCookLevinEmit
import SchubertSandwich.Permanents.CircuitCookLevinRunLayout

/-! # Effective sizes of the verifier circuit

All layer widths and gate counts are unary polynomial-time functions.
Finite transition tables can be read using the same unary indices.
-/

namespace Permanents

open Complexity

/-- A fixed table of natural values is effective at a unary index. -/
theorem unary_fixed_table (table : List ℕ) {index : List Bool → ℕ} (hi : UnaryFn index) :
    UnaryFn fun z => (table[index z]?).getD 0 := by
  induction table generalizing index with
  | nil =>
      exact (UnaryFn.const 0).of_eq (fun z => by simp)
  | cons value rest ih =>
      have hzero := FPPred.eq hi (UnaryFn.const 0)
      have htail := ih (hi.sub (UnaryFn.const 1))
      refine (UnaryFn.ite hzero (UnaryFn.const value) htail).of_eq fun z => ?_
      cases index z <;> simp

/-- The number of state, head and cell signals is unary effective. -/
theorem circuitSignalCount_unary (machine : NTM 1) {positions : List Bool → ℕ}
    (hp : UnaryFn positions) :
    UnaryFn fun z => circuitSignalCount machine (positions z) :=
  (UnaryFn.const (Fintype.card machine.Q)).add
    (((UnaryFn.const 3).mul hp).add
      ((UnaryFn.const 3).mul (hp.mul (UnaryFn.const 4))))

/-- The read tuple count is unary effective. -/
theorem circuitReadCount_unary (machine : NTM 1) {positions : List Bool → ℕ}
    (hp : UnaryFn positions) :
    UnaryFn fun z => circuitReadCount machine (positions z) :=
  (UnaryFn.const (Fintype.card machine.Q)).mul
    ((hp.mul (hp.mul hp)).mul (UnaryFn.const (4 * (4 * 4))))

/-- The gate count for one signal of one step is unary effective. -/
theorem circuitStepStride_unary (machine : NTM 1) {positions : List Bool → ℕ}
    (hp : UnaryFn positions) :
    UnaryFn fun z => circuitStepStride machine (positions z) :=
  let read := circuitReadCount_unary machine hp
  ((read.mul (UnaryFn.const 8)).add read).add (UnaryFn.const 1)

/-- The circuit assignment width before the final verdict is unary effective. -/
theorem circuitRunWidth_unary (machine : NTM 1) {positions inputs steps : List Bool → ℕ}
    (hp : UnaryFn positions) (hw : UnaryFn inputs) (ht : UnaryFn steps) :
    UnaryFn fun z => circuitRunWidth machine (positions z) (inputs z) (steps z) := by
  have hsignals := circuitSignalCount_unary machine hp
  have hstride := circuitStepStride_unary machine hp
  exact (hw.add (hsignals.add (UnaryFn.const 2))).add (ht.mul (hsignals.mul hstride))

/-- The run's gate count is its assignment width less the free inputs. -/
theorem circuitRunGates_length_unary (machine : NTM 1)
    {positions inputs steps : List Bool → ℕ} {fixedInput : List Bool → List Bool}
    (hp : UnaryFn positions) (hw : UnaryFn inputs) (ht : UnaryFn steps) :
    UnaryFn fun z =>
      (circuitRunGates machine (positions z) (fixedInput z) (inputs z) (steps z)).length := by
  refine ((circuitRunWidth_unary machine hp hw ht).sub hw).of_eq fun z => ?_
  rw [← circuitRunGates_width machine (positions z) (fixedInput z), Nat.add_sub_cancel_left]

end Permanents
