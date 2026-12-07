import SchubertSandwich.Permanents.OrientationPathRead
import SchubertSandwich.Permanents.OrientationIncidenceRead
import SchubertSandwich.Permanents.OrientationSubdivisionWire

/-! # Finite graph correspondence for the orientation wire

Consecutive numberings identify the raw vertex and edge ranges with the labelled finite graph.
Every endpoint and target is preserved, and the doubled subdivision addresses keep their edge
ordinal and endpoint-selector bit.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical

variable (n : ℕ) (formula : CNF) (segments : ℕ) (hvars : CNFInWidth n formula)

/-- Identify finite graph vertices with the raw vertex address range. -/
def orientationWireVertexEquiv :
    (cnfClauseSystem n formula hvars).OrientationVertex segments ≃
      Fin (orientationWireVertices (pair (boundedCNFCode n formula)
        (List.replicate segments true))) :=
  ((cnfClauseSystem n formula hvars).orientationVertexNumbering segments).trans
    (finCongr (orientationWireVertices_code n formula segments hvars).symm)

/-- Identify labelled finite graph edges with the raw edge address range. -/
def orientationWireEdgeEquiv :
    (cnfClauseSystem n formula hvars).OrientationEdge segments ≃
      Fin (orientationWireEdges (pair (boundedCNFCode n formula)
        (List.replicate segments true))) :=
  ((cnfClauseSystem n formula hvars).orientationEdgeNumbering segments).trans
    (finCongr (orientationWireEdges_code n formula segments hvars).symm)

/-- Number subdivision incidences by twice their old edge ordinal plus their side bit. -/
def orientationWireSubdivisionEdgeEquiv :
    ((cnfClauseSystem n formula hvars).OrientationEdge segments × Bool) ≃
      Fin (subdividedWireEdges (pair (boundedCNFCode n formula)
        (List.replicate segments true))) :=
  (((orientationWireEdgeEquiv n formula segments hvars).prodCongr finTwoEquiv.symm).trans
    finProdFinEquiv).trans (finCongr (by
      unfold subdividedWireEdges
      omega))

/-- The subdivision address records its old edge followed by its side bit. -/
theorem orientationWireSubdivisionEdgeEquiv_val
    (edge : (cnfClauseSystem n formula hvars).OrientationEdge segments) (side : Bool) :
    (orientationWireSubdivisionEdgeEquiv n formula segments hvars (edge, side)).val =
      2 * (orientationWireEdgeEquiv n formula segments hvars edge).val + side.toNat := by
  change (finTwoEquiv.symm side).val +
    2 * (orientationWireEdgeEquiv n formula segments hvars edge).val = _
  cases side <;> simp [finTwoEquiv, Nat.add_comm]

/-- Every edge constructor has exactly the two endpoint addresses of the finite graph. -/
theorem orientationWireEndpoint_code (right : Bool)
    (edge : (cnfClauseSystem n formula hvars).OrientationEdge segments) :
    orientationWireEndpoint right
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        (orientationWireEdgeEquiv n formula segments hvars edge).val =
      (orientationWireVertexEquiv n formula segments hvars
        (if right then ((cnfClauseSystem n formula hvars).orientationEndpoints segments edge).2
          else ((cnfClauseSystem n formula hvars).orientationEndpoints segments edge).1)).val := by
  rcases edge with ⟨⟨pair, segment⟩, parallel⟩ | (pair | (⟨occurrence, side⟩ | ⟨var, side⟩))
  · exact orientationWireEndpoint_path_code n formula segments hvars right pair segment parallel
  · exact orientationWireEndpoint_cyclic_code n formula segments hvars right pair
  · exact orientationWireEndpoint_occurrence_code n formula segments hvars right occurrence side
  · exact orientationWireEndpoint_unused_code n formula segments hvars right var side

/-- The target reader preserves the target of every numbered finite vertex. -/
theorem orientationWireTarget_readback
    (vertex : (cnfClauseSystem n formula hvars).OrientationVertex segments) :
    orientationWireTarget
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        (orientationWireVertexEquiv n formula segments hvars vertex).val =
      (cnfClauseSystem n formula hvars).orientationTargets segments vertex :=
  orientationWireTarget_code n formula segments hvars vertex

/-- A subdivided edge's old endpoint is the selected endpoint of the same labelled edge. -/
theorem subdividedWireOldEndpoint_code
    (edge : (cnfClauseSystem n formula hvars).OrientationEdge segments) (side : Bool) :
    subdividedWireOldEndpoint
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        (orientationWireSubdivisionEdgeEquiv n formula segments hvars (edge, side)).val =
      (orientationWireVertexEquiv n formula segments hvars
        (if side then ((cnfClauseSystem n formula hvars).orientationEndpoints segments edge).2
          else ((cnfClauseSystem n formula hvars).orientationEndpoints segments edge).1)).val := by
  rw [subdividedWireOldEndpoint, orientationWireSubdivisionEdgeEquiv_val]
  have hdiv : (2 * (orientationWireEdgeEquiv n formula segments hvars edge).val +
      side.toNat) / 2 = (orientationWireEdgeEquiv n formula segments hvars edge).val := by
    cases side <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hside : decide ((2 * (orientationWireEdgeEquiv n formula segments hvars edge).val +
      side.toNat) % 2 = 1) = side := by
    cases side <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> simp +arith
  rw [hdiv, hside]
  exact orientationWireEndpoint_code n formula segments hvars side edge

/-- A subdivided edge's new endpoint is the appended vertex bearing its old edge ordinal. -/
theorem subdividedWireNewEndpoint_code
    (edge : (cnfClauseSystem n formula hvars).OrientationEdge segments) (side : Bool) :
    subdividedWireNewEndpoint
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        (orientationWireSubdivisionEdgeEquiv n formula segments hvars (edge, side)).val =
      orientationWireVertices (pair (boundedCNFCode n formula) (List.replicate segments true)) +
        (orientationWireEdgeEquiv n formula segments hvars edge).val := by
  rw [subdividedWireNewEndpoint, orientationWireSubdivisionEdgeEquiv_val]
  congr 1
  cases side <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

end Permanents
