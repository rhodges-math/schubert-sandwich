import SchubertSandwich.Permanents.ExactlyOneOrientationCount
import SchubertSandwich.Permanents.ExactlyOneSubdivisionBounds
import SchubertSandwich.Permanents.ExactlyOnePathVertices

/-! # The simple bipartite graph realizing the satisfying assignment count -/

noncomputable section

namespace Permanents

open Complexity.SAT
open scoped Classical BigOperators

/-- The constraint multigraph has one labelled pair for each occurrence (one for an unused
variable), doubled path segments, cyclic links, and sign-dependent constraint incidences. -/
theorem constraintMultigraph_spec (n : ℕ) (formula : CNF) (hwidth : CNFInWidth n formula)
    (s : ℕ) (hs : 0 < s) :
    let system := exactlyOneClauseSystem n formula hwidth
    let endpoints := system.orientationEndpoints s
    let target := system.orientationTargets s
    let A := fun pair : system.VariablePair => (.inr (.inl (pair, false)) :
      system.OrientationVertex s)
    let B := fun pair : system.VariablePair => (.inr (.inl (pair, true)) :
      system.OrientationVertex s)
    (∀ occ, (system.occurrencePair occ).1 = system.var occ ∧
      (system.occurrencePair occ).2.val = fibreRank system.var occ) ∧
    (∀ x : system.UnusedVariable, (system.unusedPair x).2.val = 0 ∧
      max (fibreCount system.var x.val) 1 = 1) ∧
    (∀ pair, system.orientationPathVertex s pair 0 = A pair ∧
      system.orientationPathVertex s pair (Fin.last s) = B pair ∧
      endpoints (.inr (.inl pair)) = (A pair, B (system.nextVariablePair pair)) ∧
      orientationDegree endpoints (A pair) = 4 ∧ orientationDegree endpoints (B pair) = 4) ∧
    (∀ pair (j : Fin s) side,
      endpoints (.inl ((pair, j), side)) =
        (system.orientationPathVertex s pair ⟨j.val, by omega⟩,
          system.orientationPathVertex s pair ⟨j.val + 1, by omega⟩)) ∧
    (∀ occ side,
      endpoints (.inr (.inr (.inl (occ, side)))) =
        (.inr (.inl (system.occurrencePair occ, side)),
          .inl (system.clause occ, if system.sign occ then side else !side))) ∧
    (∀ x side, endpoints (.inr (.inr (.inr (x, side)))) =
      (.inr (.inl (system.unusedPair x, side)), .inr (.inr (.inr x)))) ∧
    (∀ pair j, target (system.orientationPathVertex s pair j) = 2) ∧
    (∀ clause, target (.inl (clause, false)) = 1 ∧
      target (.inl (clause, true)) = fibreCount system.clause clause - 1) ∧
    (∀ x : system.UnusedVariable, target (.inr (.inr (.inr x))) = 1) := by
  dsimp only
  let system := exactlyOneClauseSystem n formula hwidth
  refine ⟨?_, ?_, ?_, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_,
    fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · intro occ
    exact ⟨rfl, fibreRankEquiv_apply system.var (system.var occ) ⟨occ, rfl⟩⟩
  · intro x
    exact ⟨rfl, by rw [x.property]; decide⟩
  · intro pair
    exact ⟨system.orientationPathVertex_zero s pair, system.orientationPathVertex_last s hs pair,
      rfl, system.orientationDegree_first s hs pair, system.orientationDegree_last s hs pair⟩
  · intro pair j
    unfold ClauseSystem.orientationPathVertex
    split_ifs <;> rfl

/-- The constructed subdivision is simple, balanced, and has the required low-bit count. -/
theorem satOrientationModel_spec (n : ℕ) (formula : CNF) (hwidth : CNFInWidth n formula)
    (s : ℕ) (hs : 0 < s) :
    let system := exactlyOneClauseSystem n formula hwidth
    let ends := subdivisionEndpoints (system.orientationEndpoints s)
    let target := subdivisionTarget (system.orientationTargets s)
    Function.Injective ends ∧
    (∀ e, ∃ l r, ends e = (Sum.inl l, Sum.inr r)) ∧
    (∑ v, target v) = Nat.card (system.OrientationEdge s × Bool) ∧
    (∀ v, target v ≤ 2 ∧ target v ≤ orientationDegree ends v ∧
      orientationDegree ends v - target v ≤ 2) ∧
    Nat.ModEq (2 ^ s) (orientationCount ends target) (countCNF n formula) := by
  dsimp only
  let system := exactlyOneClauseSystem n formula hwidth
  have harity := (exactlyOneClauseSystem_spec n formula hwidth).2.2.2
  refine ⟨subdivisionEndpoints_injective (system.orientationEndpoints s)
    (system.orientationEndpoints_distinct s), ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨left, he⟩ := subdivisionEndpoints_bipartite (system.orientationEndpoints s) e
    exact ⟨left, e.1, he⟩
  · exact system.subdivisionTargets_sum s hs (fun c => (harity c).1)
  · exact system.subdivisionTarget_degree_bounds s hs harity
  · exact cnfOrientationCount_modEq n formula hwidth s hs

end Permanents
