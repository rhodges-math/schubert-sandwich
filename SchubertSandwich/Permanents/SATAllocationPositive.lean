import SchubertSandwich.Permanents.OrientationInputBounds
import SchubertSandwich.Permanents.OrientationAllocationRead

/-! # Positive site counts for normalized SAT allocations

The normalized exactly-one formula has a nonempty clause list. Its two
constraint vertices survive subdivision and balancing, and positive path
precision therefore yields a positive number of allocation sites.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- Normalized SAT graph wires retain at least one vertex after balancing. -/
theorem satBalancedInput_vertices_pos (n : ℕ) (f : CNF) (hthree : CNFThree f) (s : ℕ) :
    let wire := satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true))
    0 < balancedWireVertices wire := by
  let wire := satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true))
  have hclause : 0 < orientationWireClauses wire := by
    dsimp only [wire]
    rw [satOrientationWire_code n f hthree s, orientationWireClauses_code]
    exact exactlyOneCNF_constraints_pos n f
  have hbound : 2 * orientationWireClauses wire ≤ orientationWireVertices wire := by
    unfold orientationWireVertices orientationWireUnusedAddress orientationWireInnerAddress
    omega
  change 0 < orientationWireVertices wire + orientationWireEdges wire + 2 * balancedWireDelta wire
  omega

private theorem allocationSites_pos (wire : List Bool)
    (hv : 0 < balancedWireVertices wire) (hs : 0 < orientationWireSegments wire) :
    0 < allocationWireSites wire := by
  change 0 < balancedWireVertices wire * (2 * orientationWireSegments wire)
  exact Nat.mul_pos hv (Nat.mul_pos (by decide) hs)

/-- The normalized allocation writer has positive site count at positive unary precision. -/
theorem satAllocation_sites_pos (n : ℕ) (f : CNF) (hthree : CNFThree f)
    (s : ℕ) (hs : 0 < s) :
    let wire := satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true))
    0 < allocationWireSites wire := by
  let wire := satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true))
  have hv : 0 < balancedWireVertices wire := satBalancedInput_vertices_pos n f hthree s
  have hsegments : orientationWireSegments wire = s := by
    dsimp only [wire]
    rw [satOrientationWire_code n f hthree s, orientationWireSegments_code]
  exact allocationSites_pos wire hv
    (Eq.mpr (congrArg (fun t : ℕ => 0 < t) hsegments) hs)

end Permanents
