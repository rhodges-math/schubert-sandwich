import SchubertSandwich.Permanents.OrientationPairCorrespondence
import SchubertSandwich.Permanents.OrientationUnusedCorrespondence
import SchubertSandwich.Permanents.OrientationGraphNumbering

/-! # Exact graph sizes in the raw formula wire

The natural block lengths are the cardinalities of the same finite vertex and edge types.
Their offsets therefore bound the canonical constructor addresses used by the decoders.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical

variable (n : ℕ) (formula : CNF) (segments : ℕ) (hvars : CNFInWidth n formula)

private theorem pairCount_card :
    Nat.card (cnfClauseSystem n formula hvars).VariablePair =
      (cnfClauseSystem n formula hvars).variablePairCount :=
  (Nat.card_congr (cnfClauseSystem n formula hvars).variablePairNumbering).trans (Nat.card_fin _)

/-- The four raw vertex blocks have exactly the finite graph's vertex cardinality. -/
theorem orientationWireVertices_code :
    orientationWireVertices (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      Nat.card ((cnfClauseSystem n formula hvars).OrientationVertex segments) := by
  rw [orientationWireVertices, orientationWireUnusedAddress, orientationWireInnerAddress,
    orientationWireClauses_code, orientationWirePairs_code n formula segments hvars,
    orientationWireSegments_code, orientationWireUnused_code n formula segments hvars,
    ClauseSystem.card_orientationVertex, pairCount_card n formula hvars]
  omega

/-- The four raw edge blocks have exactly the finite graph's labelled-edge cardinality. -/
theorem orientationWireEdges_code :
    orientationWireEdges (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      Nat.card ((cnfClauseSystem n formula hvars).OrientationEdge segments) := by
  rw [orientationWireEdges, orientationWireUnusedStart, orientationWireIncidenceStart,
    orientationWireCyclicStart, orientationWireSegments_code,
    orientationWirePairs_code n formula segments hvars, orientationWireOccurrences_code,
    orientationWireUnused_code n formula segments hvars,
    ClauseSystem.card_orientationEdge, pairCount_card n formula hvars]

/-- The cyclic block begins immediately after twice the path count times the segment count. -/
theorem orientationWireCyclicStart_code :
    orientationWireCyclicStart (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      2 * segments * (cnfClauseSystem n formula hvars).variablePairCount := by
  rw [orientationWireCyclicStart, orientationWireSegments_code,
    orientationWirePairs_code n formula segments hvars]

/-- The occurrence block starts immediately after the path and cyclic blocks. -/
theorem orientationWireIncidenceStart_code :
    orientationWireIncidenceStart
        (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      2 * segments * (cnfClauseSystem n formula hvars).variablePairCount +
        (cnfClauseSystem n formula hvars).variablePairCount := by
  rw [orientationWireIncidenceStart, orientationWireCyclicStart_code n formula segments hvars,
    orientationWirePairs_code n formula segments hvars]

/-- The final incidence block starts after all doubled, cyclic and occurrence edges. -/
theorem orientationWireUnusedStart_code :
    orientationWireUnusedStart
        (pair (boundedCNFCode n formula) (List.replicate segments true)) =
      2 * segments * (cnfClauseSystem n formula hvars).variablePairCount +
        (cnfClauseSystem n formula hvars).variablePairCount + 2 * formula.flatten.length := by
  rw [orientationWireUnusedStart, orientationWireIncidenceStart_code n formula segments hvars,
    orientationWireOccurrences_code]

/-- Pair endpoint addresses use the finite constraint-block length. -/
theorem orientationWirePairAddress_code (pair side : ℕ) :
    orientationWirePairAddress
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true)) pair side =
      2 * formula.length + 2 * pair + side := by
  rw [orientationWirePairAddress, orientationWireClauses_code]

/-- Internal path addresses use the finite padded pair count and segment count. -/
theorem orientationWireInnerAddress_code (pair level : ℕ) :
    orientationWireInnerAddress
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true)) pair level =
      2 * formula.length + 2 * (cnfClauseSystem n formula hvars).variablePairCount +
        pair * (segments - 1) + level := by
  rw [orientationWireInnerAddress, orientationWireClauses_code,
    orientationWirePairs_code n formula segments hvars, orientationWireSegments_code]

/-- The unused-vertex block follows the last internal path address. -/
theorem orientationWireUnusedAddress_code (index : ℕ) :
    orientationWireUnusedAddress
        (pair (boundedCNFCode n formula) (List.replicate segments true)) index =
      2 * formula.length + 2 * (cnfClauseSystem n formula hvars).variablePairCount +
        (cnfClauseSystem n formula hvars).variablePairCount * (segments - 1) + index := by
  rw [orientationWireUnusedAddress, orientationWireInnerAddress_code n formula segments hvars,
    orientationWirePairs_code n formula segments hvars]
  omega

end Permanents
