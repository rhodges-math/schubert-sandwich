import SchubertSandwich.Permanents.ExactlyOneAssignmentTargets
import SchubertSandwich.Permanents.DoubledTargetExtreme
import SchubertSandwich.Permanents.OrientationSubdivision
import SchubertSandwich.Permanents.ExactlyOneCNFCode

/-! # Exactly-one assignments in the low bits of orientation counts

Mixed doubled paths contribute a multiple of the required power of two. All remaining
orientations are in bijection with satisfying assignments, and subdivision preserves the count.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical

variable {variableCount clauseCount occurrenceCount : ℕ}

/-- The labelled graph's target count and the exactly-one count have the same prescribed low
bits. -/
theorem exactOrientationCount_modEq_exactCount
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) :
    Nat.ModEq (2 ^ segments) (Nat.card (system.ExactOrientation segments)) system.exactCount := by
  change Nat.ModEq (2 ^ segments) (Nat.card (system.ExactOrientation segments))
    (Nat.card {assignment : Fin variableCount → Bool // system.ExactSatisfies assignment})
  rw [Nat.card_congr (exactAssignmentOrientationEquiv system segments hsegments)]
  exact targetOrientation_extreme_modEq segments hsegments
    (system.orientationEndpoints segments) (system.orientationTargets segments)
    (fun _ _ => rfl)
    (fun direction => ExactOrientation.uniformPathCounts system segments hsegments direction)

/-- Making the labelled graph simple and bipartite leaves the same low-bit count. -/
theorem subdivisionOrientation_modEq
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (hsegments : 0 < segments) :
    Nat.ModEq (2 ^ segments)
      (orientationCount (subdivisionEndpoints (system.orientationEndpoints segments))
        (subdivisionTarget (system.orientationTargets segments))) system.exactCount := by
  have h := orientationCount_subdivision (system.orientationEndpoints segments)
    (system.orientationTargets segments)
  have hcount : orientationCount
      (subdivisionEndpoints (system.orientationEndpoints segments))
      (subdivisionTarget (system.orientationTargets segments)) =
        Nat.card (system.ExactOrientation segments) := by
    convert h using 1 <;> try rfl
    congr 1
  rw [hcount]
  exact exactOrientationCount_modEq_exactCount system segments hsegments

end Permanents.ClauseSystem

namespace Permanents

open scoped Classical

/-- The explicit exactly-one and subdivided-graph construction preserves the SAT count modulo2^s. -/
theorem cnfOrientationCount_modEq (n : ℕ) (formula : Complexity.SAT.CNF)
    (hwidth : CNFInWidth n formula) (segments : ℕ) (hsegments : 0 < segments) :
    let system := exactlyOneClauseSystem n formula hwidth
    Nat.ModEq (2 ^ segments)
      (orientationCount (subdivisionEndpoints (system.orientationEndpoints segments))
        (subdivisionTarget (system.orientationTargets segments))) (countCNF n formula) := by
  dsimp only
  rw [← (exactlyOneClauseSystem_spec n formula hwidth).1]
  exact ClauseSystem.subdivisionOrientation_modEq _ segments hsegments

end Permanents
