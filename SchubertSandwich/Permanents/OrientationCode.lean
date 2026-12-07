import SchubertSandwich.Permanents.OrientationSubdivisionRead
import SchubertSandwich.Permanents.ExactlyOneCNFCode
import SchubertSandwich.Encodings.NaturalRecord

/-! # Polynomial-time encoding of all edges and targets of the orientation graph -/

namespace Permanents

open Complexity Encodings

/-- Convert the formula to exactly-one constraints and retain the input's unary precision. -/
def satOrientationWire (wire : List Bool) : List Bool :=
  pair (exactlyOneCNFCode (pairFst wire)) (pairSnd wire)

/-- The exactly-one graph input is computed in polynomial time. -/
theorem satOrientationWire_mem_FP : satOrientationWire ∈ FP :=
  mem_FP_pair (mem_FP_comp (f := pairFst) (g := exactlyOneCNFCode)
    pairFst_mem_FP exactlyOneCNFCode_mem_FP) pairSnd_mem_FP

/-- The graph wire contains the two endpoint columns followed by the vertex target vector. -/
def subdividedOrientationCode (wire : List Bool) : List Bool :=
  pair (naturalRecordCode (subdividedWireEdges wire) (subdividedWireOldEndpoint wire))
    (pair (naturalRecordCode (subdividedWireEdges wire) (subdividedWireNewEndpoint wire))
      (naturalRecordCode (subdividedWireVertices wire) (subdividedWireTarget wire)))

/-- The graph record with all endpoint addresses and targets is computable in polynomial time. -/
theorem subdividedOrientationCode_mem_FP : subdividedOrientationCode ∈ FP := by
  have he := subdividedWireEdges_unary id_mem_FP
  have hv := subdividedWireVertices_unary id_mem_FP
  have hlo := subdividedWireOldEndpoint_unary pairFst_mem_FP UnaryFn.index
  have hhi := subdividedWireNewEndpoint_unary pairFst_mem_FP UnaryFn.index
  have hb := subdividedWireTarget_unary pairFst_mem_FP UnaryFn.index
  exact mem_FP_pair (naturalRecordCode_mem_FP he hlo)
    (mem_FP_pair (naturalRecordCode_mem_FP he hhi) (naturalRecordCode_mem_FP hv hb))

/-- The full graph construction on a bounded 3-CNF code paired with unary precision. -/
def satOrientationCode : List Bool → List Bool := subdividedOrientationCode ∘ satOrientationWire

/-- The full graph construction takes polynomial time in the formula and unary precision. -/
theorem satOrientationCode_mem_FP : satOrientationCode ∈ FP :=
  mem_FP_comp satOrientationWire_mem_FP subdividedOrientationCode_mem_FP

end Permanents
