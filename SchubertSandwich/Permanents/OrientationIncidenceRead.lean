import SchubertSandwich.Permanents.OrientationVertexRead

/-! # Reading cyclic and incidence edge endpoints

The three edge blocks after the doubled paths recover the same cyclic successor, occurrence
pair and unused-variable pair as the finite graph. Clause signs determine the constraint side.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical

variable (n : ℕ) (formula : CNF) (segments : ℕ) (hvars : CNFInWidth n formula)

/-- The cyclic edge decoder uses the next pair in the same finite variable fibre. -/
theorem orientationWireEndpoint_cyclic_code (right : Bool)
    (pair : (cnfClauseSystem n formula hvars).VariablePair) :
    let system := cnfClauseSystem n formula hvars
    let edge : system.OrientationEdge segments := .inr (.inl pair)
    orientationWireEndpoint right
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true))
        (system.orientationEdgeNumbering segments edge).val =
      (system.orientationVertexNumbering segments
        (if right then (system.orientationEndpoints segments edge).2
          else (system.orientationEndpoints segments edge).1)).val := by
  dsimp only
  rw [ClauseSystem.orientationEdgeNumbering_cyclic, orientationWireEndpoint,
    orientationWireCyclicStart_code n formula segments hvars,
    orientationWireIncidenceStart_code n formula segments hvars]
  have hp := (cnfClauseSystem n formula hvars).variablePairIndex_lt pair
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  dsimp only
  rw [Nat.add_sub_cancel_left]
  cases right
  · simp only [Bool.false_eq_true, ite_false, ClauseSystem.orientationEndpoints,
      ClauseSystem.orientationVertexNumbering_pair, Bool.toNat_false,
      orientationWirePairAddress_code]
  · simp only [ite_true, ClauseSystem.orientationEndpoints,
      ClauseSystem.orientationVertexNumbering_pair, Bool.toNat_true,
      orientationWireNextPair_code n formula segments hvars, orientationWirePairAddress_code]

/-- Occurrence incidences recover the finite clause side after applying its literal sign. -/
theorem orientationWireEndpoint_occurrence_code (right : Bool)
    (occurrence : Fin formula.flatten.length) (side : Bool) :
    let system := cnfClauseSystem n formula hvars
    let edge : system.OrientationEdge segments := .inr (.inr (.inl (occurrence, side)))
    orientationWireEndpoint right
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        (system.orientationEdgeNumbering segments edge).val =
      (system.orientationVertexNumbering segments
        (if right then (system.orientationEndpoints segments edge).2
          else (system.orientationEndpoints segments edge).1)).val := by
  dsimp only
  rw [ClauseSystem.orientationEdgeNumbering_occurrence, orientationWireEndpoint,
    orientationWireCyclicStart_code n formula segments hvars,
    orientationWireIncidenceStart_code n formula segments hvars,
    orientationWireUnusedStart_code n formula segments hvars]
  have hi := occurrence.isLt
  have hb : side.toNat ≤ 1 := by cases side <;> decide
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hoff : 2 * segments * (cnfClauseSystem n formula hvars).variablePairCount +
        (cnfClauseSystem n formula hvars).variablePairCount + 2 * occurrence.val + side.toNat -
        (2 * segments * (cnfClauseSystem n formula hvars).variablePairCount +
          (cnfClauseSystem n formula hvars).variablePairCount) =
      2 * occurrence.val + side.toNat := by omega
  dsimp only
  rw [hoff]
  have hdiv : (2 * occurrence.val + side.toNat) / 2 = occurrence.val := by omega
  have hmod : (2 * occurrence.val + side.toNat) % 2 = side.toNat := by omega
  rw [hdiv, hmod]
  cases right
  · simp only [Bool.false_eq_true, ite_false, ClauseSystem.orientationEndpoints,
      ClauseSystem.orientationVertexNumbering_pair,
      orientationWireOccPair_code n formula segments hvars, orientationWirePairAddress_code]
  · simp only [ite_true, ClauseSystem.orientationEndpoints,
      orientationWireConstraint, orientationWireClause_code n formula segments hvars,
      orientationWireSign_code n formula segments hvars,
      ClauseSystem.orientationVertexNumbering_constraint]
    cases hsign : (cnfClauseSystem n formula hvars).sign occurrence <;> cases side <;> rfl

/-- The last edge block recovers the padded pair and the vertex of its unused variable. -/
theorem orientationWireEndpoint_unused_code (right : Bool)
    (var : (cnfClauseSystem n formula hvars).UnusedVariable) (side : Bool) :
    let system := cnfClauseSystem n formula hvars
    let edge : system.OrientationEdge segments := .inr (.inr (.inr (var, side)))
    orientationWireEndpoint right
        (pair (boundedCNFCode n formula) (List.replicate segments true))
        (system.orientationEdgeNumbering segments edge).val =
      (system.orientationVertexNumbering segments
        (if right then (system.orientationEndpoints segments edge).2
          else (system.orientationEndpoints segments edge).1)).val := by
  dsimp only
  rw [ClauseSystem.orientationEdgeNumbering_unused, orientationWireEndpoint,
    orientationWireCyclicStart_code n formula segments hvars,
    orientationWireIncidenceStart_code n formula segments hvars,
    orientationWireUnusedStart_code n formula segments hvars]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hoff : 2 * segments * (cnfClauseSystem n formula hvars).variablePairCount +
        (cnfClauseSystem n formula hvars).variablePairCount + 2 * formula.flatten.length +
        2 * ((cnfClauseSystem n formula hvars).unusedVariableNumbering var).val + side.toNat -
        (2 * segments * (cnfClauseSystem n formula hvars).variablePairCount +
          (cnfClauseSystem n formula hvars).variablePairCount + 2 * formula.flatten.length) =
      2 * ((cnfClauseSystem n formula hvars).unusedVariableNumbering var).val + side.toNat := by
    omega
  dsimp only
  rw [hoff]
  have hb : side.toNat ≤ 1 := by cases side <;> decide
  have hdiv : (2 * ((cnfClauseSystem n formula hvars).unusedVariableNumbering var).val +
      side.toNat) / 2 = ((cnfClauseSystem n formula hvars).unusedVariableNumbering var).val :=
    by omega
  have hmod : (2 * ((cnfClauseSystem n formula hvars).unusedVariableNumbering var).val +
      side.toNat) % 2 = side.toNat := by omega
  rw [hdiv, hmod]
  cases right
  · simp only [Bool.false_eq_true, ite_false, ClauseSystem.orientationEndpoints,
      orientationWireUnusedVar_code n formula segments hvars,
      orientationWirePairOffset_code n formula segments hvars var.val,
      orientationWirePairAddress_code, ClauseSystem.orientationVertexNumbering_pair]
    rfl
  · simp only [ite_true, ClauseSystem.orientationEndpoints,
      orientationWireUnusedAddress_code n formula segments hvars,
      ClauseSystem.orientationVertexNumbering_unused]

end Permanents
