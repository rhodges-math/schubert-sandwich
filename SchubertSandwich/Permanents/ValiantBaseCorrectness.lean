import SchubertSandwich.Permanents.ValiantRawPositions
import SchubertSandwich.Permanents.ValiantGraphBlocksColumns

/-!
# The uniform entry formula equals the variable and clause blocks

The four flat vertex classes are the dummy and occurrence columns of the typed cycle matrices.
Their loop and successor indicators agree because the vertex-position map is injective.
-/

namespace Permanents

private theorem indicator_position {V C M : ℕ} (system : ClauseSystem V C M)
    (row vertex : ClauseVertices system) :
    (if (clauseVertexEquiv system row).val = (clauseVertexEquiv system vertex).val
      then (1 : ℤ) else 0) = if row = vertex then 1 else 0 := by
  by_cases h : row = vertex
  · subst vertex
    simp
  · have hne : (clauseVertexEquiv system row).val ≠ (clauseVertexEquiv system vertex).val :=
      fun he => h ((clauseVertexEquiv system).injective (Fin.ext he))
    simp [h, hne]

private theorem base_variable_dummy {V C M : ℕ} (system : ClauseSystem V C M)
    (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (hvar : ∀ j : Fin M, var j.val = (system.var j).val) (v : Fin V)
    (row : ClauseVertices system) :
    clauseBaseEntry V C M var clause sign (clauseVertexEquiv system row).val
      (clauseVertexEquiv system (.inl ⟨v, 0⟩)).val = system.baseBlocks row (.inl ⟨v, 0⟩) := by
  rw [system.baseBlocks_variable_dummy_column,
    ← indicator_position system row (.inl ⟨v, 0⟩),
    ← indicator_position system row (.inl ⟨v, finRotate _ 0⟩),
    clauseVertexEquiv_variable_zero, clauseVertexEquiv_variable_first system var hvar v,
    clauseBaseEntry, ite_eq_left v.isLt]

private theorem base_clause_dummy {V C M : ℕ} (system : ClauseSystem V C M)
    (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (hclause : ∀ j : Fin M, clause j.val = (system.clause j).val) (c : Fin C)
    (row : ClauseVertices system) :
    clauseBaseEntry V C M var clause sign (clauseVertexEquiv system row).val
      (clauseVertexEquiv system (.inr ⟨c, 0⟩)).val = system.baseBlocks row (.inr ⟨c, 0⟩) := by
  have hfirst : ¬V + c.val < V := by omega
  have hsecond : V + c.val < V + C := by have := c.isLt; omega
  rw [system.baseBlocks_clause_dummy_column,
    ← indicator_position system row (.inr ⟨c, 0⟩),
    ← indicator_position system row (.inr ⟨c, finRotate _ 0⟩),
    clauseVertexEquiv_clause_zero, clauseVertexEquiv_clause_first system clause hclause c,
    clauseBaseEntry, ite_eq_right hfirst, ite_eq_left hsecond, Nat.add_sub_cancel_left]

private theorem base_variable_occurrence {V C M : ℕ} (system : ClauseSystem V C M)
    (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (hvar : ∀ j : Fin M, var j.val = (system.var j).val)
    (hsign : ∀ j : Fin M, sign j.val = system.sign j) (j : Fin M)
    (row : ClauseVertices system) :
    clauseBaseEntry V C M var clause sign (clauseVertexEquiv system row).val
      (clauseVertexEquiv system (variableOccurrence system j)).val =
        system.baseBlocks row (variableOccurrence system j) := by
  have hfirst : ¬V + C + j.val < V := by omega
  have hsecond : ¬V + C + j.val < V + C := by omega
  have hthird : V + C + j.val < V + C + M := by have := j.isLt; omega
  rw [system.baseBlocks_variable_occurrence_column]
  rw [← indicator_position system row (variableOccurrence system j),
    ← indicator_position system row (.inl ⟨system.var j, finRotate _
      (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ⟩),
    clauseVertexEquiv_variable_next system var hvar j]
  change clauseBaseEntry V C M var clause sign (clauseVertexEquiv system row).val
    (clauseVertexEquiv system (variableOccurrence system j)).val = _
  have hposition : (clauseVertexEquiv system (variableOccurrence system j)).val =
      V + C + j.val := clauseVertexEquiv_variable_occurrence system j
  rw [hposition, clauseBaseEntry, ite_eq_right hfirst,
    ite_eq_right hsecond, ite_eq_left hthird]
  dsimp only
  rw [Nat.add_sub_cancel_left, hsign j]

private theorem base_clause_occurrence {V C M : ℕ} (system : ClauseSystem V C M)
    (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (hclause : ∀ j : Fin M, clause j.val = (system.clause j).val) (j : Fin M)
    (row : ClauseVertices system) :
    clauseBaseEntry V C M var clause sign (clauseVertexEquiv system row).val
      (clauseVertexEquiv system (clauseOccurrence system j)).val =
        system.baseBlocks row (clauseOccurrence system j) := by
  have hfirst : ¬V + C + (M + j.val) < V := by omega
  have hsecond : ¬V + C + (M + j.val) < V + C := by omega
  have hthird : ¬V + C + (M + j.val) < V + C + M := by omega
  have hfourth : V + C + (M + j.val) < V + C + 2 * M := by have := j.isLt; omega
  have hposition : (clauseVertexEquiv system (clauseOccurrence system j)).val =
      V + C + (M + j.val) := clauseVertexEquiv_clause_occurrence system j
  rw [system.baseBlocks_clause_occurrence_column]
  rw [← indicator_position system row (clauseOccurrence system j),
    ← indicator_position system row (.inr ⟨system.clause j, finRotate _
      (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ⟩),
    clauseVertexEquiv_clause_next system clause hclause j,
    hposition, clauseBaseEntry, ite_eq_right hfirst,
    ite_eq_right hsecond, ite_eq_right hthird, ite_eq_left hfourth]
  dsimp only
  have hindex : V + C + (M + j.val) - (V + C + M) = j.val := by omega
  rw [hindex]

/-- The natural entry formula, reindexed by the typed vertices, is the original block matrix. -/
theorem clauseBaseEntry_eq_baseBlocks {V C M : ℕ} (system : ClauseSystem V C M)
    (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (hvar : ∀ j : Fin M, var j.val = (system.var j).val)
    (hclause : ∀ j : Fin M, clause j.val = (system.clause j).val)
    (hsign : ∀ j : Fin M, sign j.val = system.sign j) :
    (fun row column : ClauseVertices system => clauseBaseEntry V C M var clause sign
      (clauseVertexEquiv system row).val (clauseVertexEquiv system column).val) =
        system.baseBlocks := by
  funext row column
  cases column with
  | inl column =>
      rcases hcolumn : fibreVertexEquiv system.var column with v | j
      · have heq : column = ⟨v, 0⟩ := (fibreVertexEquiv system.var).injective
          (hcolumn.trans (fibreVertexEquiv_zero system.var v).symm)
        subst column
        exact base_variable_dummy system var clause sign hvar v row
      · have heq : column =
            ⟨system.var j, (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ⟩ :=
          (fibreVertexEquiv system.var).injective
            (hcolumn.trans (fibreVertexEquiv_occurrence system.var j).symm)
        subst column
        exact base_variable_occurrence system var clause sign hvar hsign j row
  | inr column =>
      rcases hcolumn : fibreVertexEquiv system.clause column with c | j
      · have heq : column = ⟨c, 0⟩ := (fibreVertexEquiv system.clause).injective
          (hcolumn.trans (fibreVertexEquiv_zero system.clause c).symm)
        subst column
        exact base_clause_dummy system var clause sign hclause c row
      · have heq : column =
            ⟨system.clause j, (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ⟩ :=
          (fibreVertexEquiv system.clause).injective
            (hcolumn.trans (fibreVertexEquiv_occurrence system.clause j).symm)
        subst column
        exact base_clause_occurrence system var clause sign hclause j row

end Permanents
