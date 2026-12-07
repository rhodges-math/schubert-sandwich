import SchubertSandwich.Permanents.OrientationAllocationCode
import SchubertSandwich.Permanents.OrientationCode

/-! # Constructing interval allocations from a serialized subdivision and unary precision -/

namespace Permanents

open Complexity Encodings

private def graphCodeFirst (input : List Bool) := pairFst (pairFst input)
private def graphCodeLast (input : List Bool) := pairFst (pairSnd (pairFst input))
private def graphCodeTargets (input : List Bool) := pairSnd (pairSnd (pairFst input))
private def graphCodeEdges (input : List Bool) := (pairFst (graphCodeFirst input)).length
private def graphCodeVertices (input : List Bool) := (pairFst (graphCodeTargets input)).length
private def graphCodeBoundary (input : List Bool) :=
  graphCodeVertices input - graphCodeEdges input / 2
private def graphCodeDelta (input : List Bool) := (graphCodeEdges input / 2) % 2

private theorem graphCodeFirst_mem_FP {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    (fun q => graphCodeFirst (Z q)) ∈ FP :=
  mem_FP_comp (mem_FP_comp hZ pairFst_mem_FP) pairFst_mem_FP

private theorem graphCodeLast_mem_FP {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    (fun q => graphCodeLast (Z q)) ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp hZ pairFst_mem_FP) pairSnd_mem_FP) pairFst_mem_FP

private theorem graphCodeTargets_mem_FP {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    (fun q => graphCodeTargets (Z q)) ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp hZ pairFst_mem_FP) pairSnd_mem_FP) pairSnd_mem_FP

private theorem graphCodeEdges_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun q => graphCodeEdges (Z q)) :=
  UnaryFn.length (mem_FP_comp (graphCodeFirst_mem_FP hZ) pairFst_mem_FP)

private theorem graphCodeVertices_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun q => graphCodeVertices (Z q)) :=
  UnaryFn.length (mem_FP_comp (graphCodeTargets_mem_FP hZ) pairFst_mem_FP)

private theorem graphCodeBoundary_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun q => graphCodeBoundary (Z q)) :=
  (graphCodeVertices_unary hZ).sub ((graphCodeEdges_unary hZ).div (UnaryFn.const 2))

private theorem graphCodeDelta_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun q => graphCodeDelta (Z q)) :=
  ((graphCodeEdges_unary hZ).div (UnaryFn.const 2)).mod (UnaryFn.const 2)

attribute [local irreducible] subdividedOrientationCode orientationAllocationFields

end Permanents
