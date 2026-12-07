import SchubertSandwich.Permanents.OrientationGraphWire

/-! # Integer addresses for the subdivided graph

All old vertices precede the fresh edge vertices. The two labelled half-edges are
ordered by old edge and endpoint, and always join an old vertex to its new vertex.
-/

noncomputable section

namespace Permanents

/-- Add one new vertex for each original edge. -/
def subdividedWireVertices (wire : List Bool) : ℕ :=
  orientationWireVertices wire + orientationWireEdges wire

/-- Each original edge is replaced by two labelled half-edges. -/
def subdividedWireEdges (wire : List Bool) : ℕ := 2 * orientationWireEdges wire

/-- The left endpoint is the old endpoint matching the half-edge side. -/
def subdividedWireOldEndpoint (wire : List Bool) (edge : ℕ) : ℕ :=
  orientationWireEndpoint (decide (edge % 2 = 1)) wire (edge / 2)

/-- Both half-edges of an original edge go to its new vertex. -/
def subdividedWireNewEndpoint (wire : List Bool) (edge : ℕ) : ℕ :=
  orientationWireVertices wire + edge / 2

/-- The original targets are unchanged and each new vertex targets one. -/
def subdividedWireTarget (wire : List Bool) (vertex : ℕ) : ℕ :=
  if vertex < orientationWireVertices wire then orientationWireTarget wire vertex else 1

end Permanents
