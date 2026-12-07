import SchubertSandwich.Permanents.OrientationWireSizeRead

/-! # Vertex fields in the consecutive orientation graph code

Constraint, pair, interior and unused vertices retain their finite targets under numbering.
The path-address reader also agrees with the finite path at every level, including its endpoints.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical

variable (n : ℕ) (formula : CNF) (segments : ℕ) (hvars : CNFInWidth n formula)

/-- Every bounded path level has the address of the same finite graph vertex. -/
theorem orientationWirePathAddress_code
    (pair : (cnfClauseSystem n formula hvars).VariablePair) (level : Fin (segments + 1)) :
    orientationWirePathAddress
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true))
        ((cnfClauseSystem n formula hvars).variablePairIndex pair) level.val =
      ((cnfClauseSystem n formula hvars).orientationVertexNumbering segments
        ((cnfClauseSystem n formula hvars).orientationPathVertex segments pair level)).val := by
  by_cases hzero : level.val = 0
  · simp only [orientationWirePathAddress, hzero, ite_true,
      ClauseSystem.orientationPathVertex, dite_true,
      orientationWirePairAddress_code, ClauseSystem.orientationVertexNumbering_pair,
      Bool.toNat_false, Nat.add_zero]
  · by_cases hlast : level.val = segments
    · have hs0 : segments ≠ 0 := by omega
      simp only [orientationWirePathAddress, hlast, hs0, ite_false,
        orientationWireSegments_code, ite_true,
        ClauseSystem.orientationPathVertex, dite_false, dite_true,
        orientationWirePairAddress_code, ClauseSystem.orientationVertexNumbering_pair,
        Bool.toNat_true]
    · simp only [orientationWirePathAddress, hzero, ite_false,
        orientationWireSegments_code, hlast, ClauseSystem.orientationPathVertex,
        dite_false, orientationWireInnerAddress_code n formula segments hvars,
        ClauseSystem.orientationVertexNumbering_internal]

/-- The target reader recovers the finite constraint, pair, interior or unused target. -/
theorem orientationWireTarget_code
    (vertex : (cnfClauseSystem n formula hvars).OrientationVertex segments) :
    orientationWireTarget
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        ((cnfClauseSystem n formula hvars).orientationVertexNumbering segments vertex).val =
      (cnfClauseSystem n formula hvars).orientationTargets segments vertex := by
  let system := cnfClauseSystem n formula hvars
  rcases vertex with ⟨clause, side⟩ | (⟨pair, side⟩ | (⟨pair, level⟩ | var))
  · rw [ClauseSystem.orientationVertexNumbering_constraint]
    have hc := clause.isLt
    unfold orientationWireTarget
    rw [orientationWireClauses_code]
    cases side <;> simp only [Bool.toNat_false, Bool.toNat_true]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      have hdiv : (2 * clause.val + 1) / 2 = clause.val := by omega
      rw [hdiv, orientationWireClauseCount_code n formula segments hvars clause]
      rfl
  · rw [ClauseSystem.orientationVertexNumbering_pair]
    have hp := system.variablePairIndex_lt pair
    dsimp only [system] at hp
    have hside : side.toNat ≤ 1 := by cases side <;> decide
    unfold orientationWireTarget
    rw [orientationWireClauses_code,
      orientationWireUnusedAddress_code n formula segments hvars]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl
  · rw [ClauseSystem.orientationVertexNumbering_internal]
    have hp := (finProdFinEquiv (system.variablePairNumbering pair, level)).isLt
    change level.val + (segments - 1) * system.variablePairIndex pair <
      system.variablePairCount * (segments - 1) at hp
    rw [Nat.mul_comm (segments - 1)] at hp
    dsimp only [system] at hp
    unfold orientationWireTarget
    rw [orientationWireClauses_code,
      orientationWireUnusedAddress_code n formula segments hvars]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl
  · rw [ClauseSystem.orientationVertexNumbering_unused]
    unfold orientationWireTarget
    rw [orientationWireClauses_code,
      orientationWireUnusedAddress_code n formula segments hvars]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

end Permanents
