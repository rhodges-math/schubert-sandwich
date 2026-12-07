import SchubertSandwich.Permanents.OrientationBalancedInput
import SchubertSandwich.Permanents.OrientationAllocationCompile

/-! # Inclusive allocation intervals for numbered balanced graphs

The wire fields identify the finite bipartite graph used by the interval
compiler. Its numbered capacity-two intervals have precisely those endpoint
reads, and preserve the orientation count modulo the prescribed power of two.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical BigOperators

/-- Compile a realized balanced graph into its finite inclusive allocation intervals. -/
theorem balancedAllocation_spec (wire : List Bool) (count : ℕ)
    (hreal : BalancedWireRealization wire count) (hs : 0 < orientationWireSegments wire) :
    ∃ a : AllocationIntervals (allocationWireSites wire),
      (∀ job, (allocationWireJobLeft wire job.val, allocationWireJobRight wire job.val) =
        ((a.left job).val, (a.right job).val)) ∧
      Nat.ModEq (2 ^ orientationWireSegments wire) a.count count := by
  obtain ⟨ends, targets, hEndpointPair, hTarget, hCross, hBounds, hSum, hEven, hCount⟩ := hreal
  let fields := orientationAllocationFields wire
  let horder : ∀ edge, (ends edge).1 < (ends edge).2 := fun edge => by
    change (ends edge).1.val < (ends edge).2.val
    exact lt_of_lt_of_le (hCross edge).1 (hCross edge).2
  let numbering := orientationTwoJobNumbering hs targets (fun v => (hBounds v).1) hSum
  let a := orientationAllocationIntervals hs ends targets horder numbering
  have hc := orientationAllocation_compile hs fields rfl rfl rfl ends targets
    (fun e => congrArg Prod.fst (hEndpointPair e))
    (fun e => congrArg Prod.snd (hEndpointPair e)) hTarget
    (balancedWireBoundary wire) hCross (fun v => (hBounds v).1)
    (fun v => (hBounds v).2.2) hSum hEven
  change (∀ job, (fields.jobLeft job.val, fields.jobRight job.val) =
      ((a.left job).val, (a.right job).val)) ∧
    Nat.ModEq (2 ^ orientationWireSegments wire) a.count (orientationCount ends targets) at hc
  refine ⟨a, hc.1, ?_⟩
  have h := hc.2
  rwa [hCount] at h

end Permanents
