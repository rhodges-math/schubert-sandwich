import SchubertSandwich.Paper.PieriTripleCode
import SchubertSandwich.Permanents.OrientationCode
import SchubertSandwich.Permanents.OrientationAllocationRead

/-! # The uniform SAT-to-Pieri query program

The query builds exactly-one constraints, the balanced orientation graph and the capacity-two
intervals, then writes the Pieri triple from the same endpoint readers.
-/

namespace Sandwich

open Complexity Permanents

/-- Construct the external Pieri triple from a bounded formula paired with unary precision. -/
def satPieriQuery (code : List Bool) : List Bool :=
  let wire := satOrientationWire code
  pieriTripleCode (allocationWireSites wire) (allocationWireJobLeft wire)
    (allocationWireJobRight wire)

/-- The complete query construction is polynomial-time on every binary input. -/
theorem satPieriQuery_mem_FP : satPieriQuery ∈ FP := by
  have hZ := mem_FP_comp pairFst_mem_FP satOrientationWire_mem_FP
  exact pieriTripleCode_mem_FP (allocationWireSites_unary satOrientationWire_mem_FP)
    (allocationWireJobLeft_unary hZ UnaryFn.index)
    (allocationWireJobRight_unary hZ UnaryFn.index)

end Sandwich
