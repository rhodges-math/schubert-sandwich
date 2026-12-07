import SchubertSandwich.Permanents.OrientationVertexRead

/-! # Reading doubled path endpoints from consecutive edge addresses

Division by the doubled path length recovers its pair and its segment. The parallel-edge bit
has no effect on either endpoint, while the endpoint selector advances the recovered level.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical

variable (n : ℕ) (formula : CNF) (segments : ℕ) (hvars : CNFInWidth n formula)

/-- Both parallel edges decode to the same two finite path vertices. -/
theorem orientationWireEndpoint_path_code (right : Bool)
    (pair : (cnfClauseSystem n formula hvars).VariablePair)
    (segment : Fin segments) (parallel : Bool) :
    let system := cnfClauseSystem n formula hvars
    let edge : system.OrientationEdge segments := .inl ((pair, segment), parallel)
    orientationWireEndpoint right
        (Complexity.pair (boundedCNFCode n formula) (List.replicate segments true))
        (system.orientationEdgeNumbering segments edge).val =
      (system.orientationVertexNumbering segments
        (if right then (system.orientationEndpoints segments edge).2
          else (system.orientationEndpoints segments edge).1)).val := by
  dsimp only
  rw [ClauseSystem.orientationEdgeNumbering_path, orientationWireEndpoint,
    orientationWireCyclicStart_code n formula segments hvars]
  have hp := (cnfClauseSystem n formula hvars).variablePairIndex_lt pair
  have ht := segment.isLt
  have hb : parallel.toNat ≤ 1 := by cases parallel <;> decide
  have hs : 0 < 2 * segments := by omega
  have hrem : 2 * segment.val + parallel.toNat < 2 * segments := by omega
  have hfull : 2 * segments * (cnfClauseSystem n formula hvars).variablePairIndex pair +
      2 * segment.val + parallel.toNat <
      2 * segments * (cnfClauseSystem n formula hvars).variablePairCount := by
    calc
      _ < 2 * segments * (cnfClauseSystem n formula hvars).variablePairIndex pair +
          2 * segments := by omega
      _ = ((cnfClauseSystem n formula hvars).variablePairIndex pair + 1) *
          (2 * segments) := by ring
      _ ≤ (cnfClauseSystem n formula hvars).variablePairCount * (2 * segments) :=
        Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  rw [ite_eq_left hfull, orientationWireSegments_code]
  dsimp only
  have hsplit : 2 * segments * (cnfClauseSystem n formula hvars).variablePairIndex pair +
        2 * segment.val + parallel.toNat =
      2 * segments * (cnfClauseSystem n formula hvars).variablePairIndex pair +
        (2 * segment.val + parallel.toNat) := by omega
  rw [hsplit, Nat.mul_add_div hs, Nat.div_eq_of_lt hrem, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem]
  have hdiv : (2 * segment.val + parallel.toNat) / 2 = segment.val := by omega
  rw [hdiv]
  cases right
  · simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false,
      ClauseSystem.orientationEndpoints] using
      orientationWirePathAddress_code n formula segments hvars pair
        (⟨segment.val, by omega⟩ : Fin (segments + 1))
  · simpa only [Bool.toNat_true, ite_true,
      ClauseSystem.orientationEndpoints] using
      orientationWirePathAddress_code n formula segments hvars pair
        (⟨segment.val + 1, by omega⟩ : Fin (segments + 1))

end Permanents
