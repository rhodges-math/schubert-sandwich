import SchubertSandwich.Paper.SATPieriProgram
import SchubertSandwich.Paper.PieriTripleSpec
import SchubertSandwich.Permanents.SATAllocation

/-! # The SAT count in the low bits of a restricted Schubert coefficient

The one query uses the same consecutive interval endpoints as the orientation compiler.
Its exact allocation coefficient has the satisfying assignment count as its low-bit residue.
-/

noncomputable section

namespace Sandwich

open Complexity Complexity.SAT Permanents

/-- Every valid 3-CNF and positive unary precision produce a restricted query
with the SAT residue. -/
theorem satPieriQuery_spec (N : ℕ) (F : CNF) (hwidth : CNFInWidth N F)
    (hthree : CNFThree F) (s : ℕ) (hs : 0 < s) :
    SingleCyclePieriCode (satPieriQuery (pair (boundedCNFCode N F) (List.replicate s true))) ∧
      Nat.ModEq (2 ^ s)
        (schubert (satPieriQuery (pair (boundedCNFCode N F) (List.replicate s true))))
        (countCNF N F) := by
  let wire := satOrientationWire (pair (boundedCNFCode N F) (List.replicate s true))
  obtain ⟨a, hread, hm, _, hcount⟩ := satAllocation_spec N F hwidth hthree s hs
  have hcode : SingleCyclePieriCode (pieriTripleCode (allocationWireSites wire)
      (allocationWireJobLeft wire) (allocationWireJobRight wire)) ∧
      schubert (pieriTripleCode (allocationWireSites wire)
        (allocationWireJobLeft wire) (allocationWireJobRight wire)) = a.count :=
    pieriTripleCode_spec (m := allocationWireSites wire) a hm
      (allocationWireJobLeft wire) (allocationWireJobRight wire) hread
  change SingleCyclePieriCode (pieriTripleCode (allocationWireSites wire)
      (allocationWireJobLeft wire) (allocationWireJobRight wire)) ∧
    Nat.ModEq (2 ^ s) (schubert (pieriTripleCode (allocationWireSites wire)
      (allocationWireJobLeft wire) (allocationWireJobRight wire))) (countCNF N F)
  refine ⟨hcode.1, ?_⟩
  rw [hcode.2]
  exact hcount

end Sandwich
