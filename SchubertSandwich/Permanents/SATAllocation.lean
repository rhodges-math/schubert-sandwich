import SchubertSandwich.Permanents.SATAllocationCompile
import SchubertSandwich.Permanents.SATAllocationPositive

/-! # SAT counts as allocation residues

The normalized SAT orientation graph gives the inclusive intervals read from
its raw wire. The interval count agrees modulo 2^s first with that graph's
orientation count and then with the original satisfying-assignment count.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical

/-- The SAT allocation wire realizes positive capacity-two intervals with both count residues. -/
theorem satAllocation_spec (n : ℕ) (f : CNF) (hwidth : CNFInWidth n f)
    (hthree : CNFThree f) (s : ℕ) (hs : 0 < s) :
    let system := exactlyOneClauseSystem n f hwidth
    let wire := satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true))
    ∃ a : AllocationIntervals (allocationWireSites wire),
      (∀ job, (allocationWireJobLeft wire job.val, allocationWireJobRight wire job.val) =
        ((a.left job).val, (a.right job).val)) ∧
      0 < allocationWireSites wire ∧
      Nat.ModEq (2 ^ s) a.count
        (orientationCount (subdivisionEndpoints (system.orientationEndpoints s))
          (subdivisionTarget (system.orientationTargets s))) ∧
      Nat.ModEq (2 ^ s) a.count (countCNF n f) := by
  let system := exactlyOneClauseSystem n f hwidth
  let wire := satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true))
  let count := orientationCount (subdivisionEndpoints (system.orientationEndpoints s))
    (subdivisionTarget (system.orientationTargets s))
  have hreal : BalancedWireRealization wire count := satBalancedInput_spec n f hwidth hthree s hs
  have hsegments : orientationWireSegments wire = s := by
    dsimp only [wire]
    rw [satOrientationWire_code n f hthree s, orientationWireSegments_code]
  have hs' : 0 < orientationWireSegments wire :=
    Eq.mpr (congrArg (fun t : ℕ => 0 < t) hsegments) hs
  obtain ⟨a, hread, hcount⟩ := balancedAllocation_spec wire count hreal hs'
  have hcount' : Nat.ModEq (2 ^ s) a.count count :=
    Eq.mp (congrArg (fun t : ℕ => Nat.ModEq (2 ^ t) a.count count) hsegments) hcount
  exact ⟨a, hread, satAllocation_sites_pos n f hthree s hs, hcount',
    hcount'.trans (cnfOrientationCount_modEq n f hwidth s hs)⟩

end Permanents
