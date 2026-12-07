import SchubertSandwich.Permanents.OrientationSubdivisionWire
import SchubertSandwich.Permanents.OrientationEdgeRead

/-! # Polynomial-time reads from the bipartite subdivision -/

namespace Permanents

open Complexity

/-- The total number of old and new vertices is computable in unary polynomial time. -/
theorem subdividedWireVertices_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => subdividedWireVertices (Z z)) :=
  (orientationWireVertices_unary hZ).add (orientationWireEdges_unary hZ)

/-- Counting labelled half-edges is a unary polynomial-time computation. -/
theorem subdividedWireEdges_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => subdividedWireEdges (Z z)) :=
  (UnaryFn.const 2).mul (orientationWireEdges_unary hZ)

/-- The old endpoint of a chosen half-edge is a unary polynomial-time read. -/
theorem subdividedWireOldEndpoint_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => subdividedWireOldEndpoint (Z z) (I z)) := by
  have hd := hI.div (UnaryFn.const 2)
  have hr := FPPred.eq (hI.mod (UnaryFn.const 2)) (UnaryFn.const 1)
  refine (UnaryFn.ite hr (orientationWireEndpoint_unary true hZ hd)
    (orientationWireEndpoint_unary false hZ hd)).of_eq fun z => ?_
  by_cases h : I z % 2 = 1 <;> simp [subdividedWireOldEndpoint, h]

/-- The new endpoint of a half-edge is its original edge's new vertex. -/
theorem subdividedWireNewEndpoint_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => subdividedWireNewEndpoint (Z z) (I z)) :=
  (orientationWireVertices_unary hZ).add (hI.div (UnaryFn.const 2))

/-- The target at a subdivision vertex is computable in unary polynomial time. -/
theorem subdividedWireTarget_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => subdividedWireTarget (Z z) (I z)) :=
  UnaryFn.ite (FPPred.lt hI (orientationWireVertices_unary hZ))
    (orientationWireTarget_unary hZ hI) (UnaryFn.const 1)

end Permanents
