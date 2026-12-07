import SchubertSandwich.Permanents.OrientationBalanceWire
import SchubertSandwich.Permanents.OrientationSubdivisionRead

/-! # Polynomial-time reads after balancing the bipartition targets -/

namespace Permanents

open Complexity

/-- The optional edge count is computable in unary polynomial time. -/
theorem balancedWireDelta_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => balancedWireDelta (Z z)) :=
  (orientationWireEdges_unary hZ).mod (UnaryFn.const 2)

/-- Counting the vertices of the balanced graph is a unary polynomial-time computation. -/
theorem balancedWireVertices_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => balancedWireVertices (Z z)) :=
  (subdividedWireVertices_unary hZ).add ((UnaryFn.const 2).mul (balancedWireDelta_unary hZ))

/-- Counting the edges of the balanced graph is a unary polynomial-time computation. -/
theorem balancedWireEdges_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => balancedWireEdges (Z z)) :=
  (subdividedWireEdges_unary hZ).add (balancedWireDelta_unary hZ)

/-- The balanced left endpoint has a unary polynomial-time address. -/
theorem balancedWireLeftEndpoint_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => balancedWireLeftEndpoint (Z z) (I z)) :=
  UnaryFn.ite (FPPred.lt hI (subdividedWireEdges_unary hZ))
    (subdividedWireOldEndpoint_unary hZ hI) (orientationWireVertices_unary hZ)

/-- The balanced right endpoint has a unary polynomial-time address. -/
theorem balancedWireRightEndpoint_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => balancedWireRightEndpoint (Z z) (I z)) :=
  UnaryFn.ite (FPPred.lt hI (subdividedWireEdges_unary hZ))
    ((subdividedWireNewEndpoint_unary hZ hI).add (balancedWireDelta_unary hZ))
    ((subdividedWireVertices_unary hZ).add (balancedWireDelta_unary hZ))

/-- The balanced target is computable in unary polynomial time. -/
theorem balancedWireTarget_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => balancedWireTarget (Z z) (I z)) :=
  UnaryFn.ite (FPPred.lt hI (orientationWireVertices_unary hZ))
    (orientationWireTarget_unary hZ hI)
    (UnaryFn.ite (FPPred.lt hI ((subdividedWireVertices_unary hZ).add (balancedWireDelta_unary hZ)))
      (UnaryFn.const 1) (UnaryFn.const 0))

end Permanents
