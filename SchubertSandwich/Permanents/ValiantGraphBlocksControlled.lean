import SchubertSandwich.Permanents.ValiantGraphBlocksColumns
import SchubertSandwich.Permanents.ValiantSubdivisions

/-! # Forced port columns and selected cycle blocks

The two marked ports of an occurrence have distinct sources. Selecting one port replaces
precisely its original column, giving the variable and clause cycle matrices for that choice.
-/

namespace Permanents

private def portIndex {M : ℕ} (edge : Fin (2 * M)) : Fin M × Fin 2 :=
  (⟨edge.val / 2, by have := edge.isLt; omega⟩, ⟨edge.val % 2, Nat.mod_lt _ (by omega)⟩)

private def portEdge {M : ℕ} (j : Fin M) (port : Fin 2) : Fin (2 * M) :=
  ⟨2 * j.val + port.val, by have := j.isLt; have := port.isLt; omega⟩

private theorem portIndex_edge {M : ℕ} (j : Fin M) (port : Fin 2) :
    portIndex (portEdge j port) = (j, port) := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [portIndex, portEdge] <;> omega

private theorem portIndex_injective (M : ℕ) :
    Function.Injective (portIndex (M := M)) := by
  intro i j h
  have hq := congrArg (fun p : Fin M × Fin 2 => p.1.val) h
  have hr := congrArg (fun p : Fin M × Fin 2 => p.2.val) h
  dsimp [portIndex] at hq hr
  apply Fin.ext
  omega

private theorem fibre_cases {M N : ℕ} (label : Fin M → Fin N)
    (vertex : Σ v, Fin (fibreCount label v + 1)) :
    (∃ v, vertex = ⟨v, 0⟩) ∨
      ∃ j, vertex = ⟨label j, (fibreRankEquiv label (label j) ⟨j, rfl⟩).succ⟩ := by
  cases h : fibreVertexEquiv label vertex with
  | inl v =>
    exact Or.inl ⟨v, (fibreVertexEquiv label).injective
      (h.trans (fibreVertexEquiv_zero label v).symm)⟩
  | inr j =>
    exact Or.inr ⟨j, (fibreVertexEquiv label).injective
      (h.trans (fibreVertexEquiv_occurrence label j).symm)⟩

namespace ClauseSystem

variable {V C M : ℕ}

/-- The selected marked columns are exactly the selected variable and clause cycle blocks. -/
theorem controlledColumns_eq_selectedBlocks (system : ClauseSystem V C M)
    (choice : Fin M → Fin 2) :
    controlledColumns system.baseBlocks
      (fun edge : Fin (2 * M) => clausePortSource system
        (⟨edge.val / 2, by have := edge.isLt; omega⟩,
          ⟨edge.val % 2, Nat.mod_lt _ (by omega)⟩))
      (fun edge : Fin (2 * M) => clausePortTarget system
        (⟨edge.val / 2, by have := edge.isLt; omega⟩,
          ⟨edge.val % 2, Nat.mod_lt _ (by omega)⟩))
      (subdivisionChoice M choice) = system.selectedBlocks choice := by
  let source := fun edge : Fin (2 * M) => clausePortSource system (portIndex edge)
  let target := fun edge : Fin (2 * M) => clausePortTarget system (portIndex edge)
  change controlledColumns system.baseBlocks source target (subdivisionChoice M choice) = _
  have hsource : Function.Injective source :=
    (clausePortSource_injective system).comp (portIndex_injective M)
  have hflag (j : Fin M) (port : Fin 2) :
      subdivisionChoice M choice (portEdge j port) = decide (choice j = port) := by
    have hp := portIndex_edge j port
    have hj := congrArg (fun p : Fin M × Fin 2 => p.1) hp
    have hv := congrArg (fun p : Fin M × Fin 2 => p.2.val) hp
    simp only [subdivisionChoice]
    change decide ((choice (portIndex (portEdge j port)).1).val =
      (portIndex (portEdge j port)).2.val) = _
    rw [hj, hv]
    simp only [Fin.val_inj]
  have hdummy (vertex : ClauseVertices system)
      (hvertex : (clauseVertexEquiv system vertex).val < V + C) :
      ∀ edge, vertex ≠ source edge := by
    intro edge heq
    have hval := congrArg (fun v => (clauseVertexEquiv system v).val) heq
    change (clauseVertexEquiv system vertex).val =
      (clauseVertexEquiv system (clausePortSource system (portIndex edge))).val at hval
    rw [clausePortSource_val] at hval
    omega
  have hvariable (row : ClauseVertices system) (j : Fin M) :
      controlledColumns system.baseBlocks source target (subdivisionChoice M choice)
        row (variableOccurrence system j) =
      system.selectedBlocks choice row (variableOccurrence system j) := by
    have h := controlledColumns_source system.baseBlocks source target
      (subdivisionChoice M choice) hsource row (portEdge j 0)
    simpa only [source, target, portIndex_edge, clausePortSource, ite_true, hflag,
      decide_eq_true_eq, system.selectedBlocks_variable_port_column] using h
  have hclause (row : ClauseVertices system) (j : Fin M) :
      controlledColumns system.baseBlocks source target (subdivisionChoice M choice)
        row (clauseOccurrence system j) =
      system.selectedBlocks choice row (clauseOccurrence system j) := by
    have hone : (1 : Fin 2) ≠ 0 := by decide
    have h := controlledColumns_source system.baseBlocks source target
      (subdivisionChoice M choice) hsource row (portEdge j 1)
    simpa only [source, target, portIndex_edge, clausePortSource, clausePortTarget,
      hone, ite_false, hflag, decide_eq_true_eq,
      system.selectedBlocks_clause_port_column] using h
  funext row col
  cases col with
  | inl vertex =>
    rcases fibre_cases system.var vertex with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · rw [controlledColumns_other _ _ _ _ _ _ (hdummy _ (by
        rw [clauseVertexEquiv_variable_zero]
        have := v.isLt
        omega)), system.selectedBlocks_variable_dummy_column]
    · exact hvariable row j
  | inr vertex =>
    rcases fibre_cases system.clause vertex with ⟨c, rfl⟩ | ⟨j, rfl⟩
    · rw [controlledColumns_other _ _ _ _ _ _ (hdummy _ (by
        rw [clauseVertexEquiv_clause_zero]
        have := c.isLt
        omega)), system.selectedBlocks_clause_dummy_column]
    · exact hclause row j

end ClauseSystem

end Permanents
