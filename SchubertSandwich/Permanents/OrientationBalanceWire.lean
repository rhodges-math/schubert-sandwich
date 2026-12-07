import SchubertSandwich.Permanents.OrientationSubdivisionWire

/-! # Addresses after balancing the bipartition targets -/

namespace Permanents

/-- The old target sum equals the original edge count, so its parity decides the extra edge. -/
def balancedWireDelta (wire : List Bool) : ℕ := orientationWireEdges wire % 2

/-- Every added edge has one fresh vertex in each part. -/
def balancedWireVertices (wire : List Bool) : ℕ :=
  subdividedWireVertices wire + 2 * balancedWireDelta wire

/-- The extra edge, when present, follows the original half-edges. -/
def balancedWireEdges (wire : List Bool) : ℕ :=
  subdividedWireEdges wire + balancedWireDelta wire

/-- The fresh left vertex follows the old left vertices. -/
def balancedWireBoundary (wire : List Bool) : ℕ :=
  orientationWireVertices wire + balancedWireDelta wire

/-- The left endpoints keep their addresses and the new edge uses the fresh left vertex. -/
def balancedWireLeftEndpoint (wire : List Bool) (edge : ℕ) : ℕ :=
  if edge < subdividedWireEdges wire then subdividedWireOldEndpoint wire edge
  else orientationWireVertices wire

/-- The right addresses shift past the fresh left vertex, with the fresh right vertex last. -/
def balancedWireRightEndpoint (wire : List Bool) (edge : ℕ) : ℕ :=
  if edge < subdividedWireEdges wire then
    subdividedWireNewEndpoint wire edge + balancedWireDelta wire
  else subdividedWireVertices wire + balancedWireDelta wire

/-- The fresh left endpoint gets target one and the fresh right endpoint target zero. -/
def balancedWireTarget (wire : List Bool) (vertex : ℕ) : ℕ :=
  if vertex < orientationWireVertices wire then orientationWireTarget wire vertex
  else if vertex < subdividedWireVertices wire + balancedWireDelta wire then 1 else 0

end Permanents
