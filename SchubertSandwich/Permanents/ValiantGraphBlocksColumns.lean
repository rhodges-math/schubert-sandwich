import SchubertSandwich.Permanents.ValiantGraphBlocks

/-! # Dummy and occurrence columns of the original graph

The dummy columns contain both full-cycle choices. At an occurrence, selecting the
variable port forces the false-literal edge and selecting the clause port forces its loop.
-/

namespace Permanents.ClauseSystem

variable {V C M : ℕ}

/-- A variable dummy supplies its loop and its successor, including a doubled singleton loop. -/
theorem baseBlocks_variable_dummy_column (system : ClauseSystem V C M) (v : Fin V)
    (row : ClauseVertices system) :
    system.baseBlocks row (.inl ⟨v, 0⟩) =
      (if row = .inl ⟨v, 0⟩ then 1 else 0) +
      (if row = .inl ⟨v, finRotate _ 0⟩ then 1 else 0) := by
  simpa only [variableBaseLoopWeight, variableBaseCycleWeight, Fin.cases_zero] using
    system.baseBlocks_variable_column v 0 row

/-- A clause dummy supplies a loop minus its successor, cancelling for an empty clause. -/
theorem baseBlocks_clause_dummy_column (system : ClauseSystem V C M) (c : Fin C)
    (row : ClauseVertices system) :
    system.baseBlocks row (.inr ⟨c, 0⟩) =
      (if row = .inr ⟨c, 0⟩ then 1 else 0) -
      (if row = .inr ⟨c, finRotate _ 0⟩ then 1 else 0) := by
  have h := system.baseBlocks_clause_column c 0 row
  simp only [clauseBaseCycleWeight, Fin.cases_zero] at h
  convert h using 1
  split <;> simp_all [sub_eq_add_neg]
  all_goals split <;> rfl

/-- A variable occurrence keeps its true-literal loop or successor edge. -/
theorem baseBlocks_variable_occurrence_column (system : ClauseSystem V C M) (j : Fin M)
    (row : ClauseVertices system) :
    let rank := fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩
    system.baseBlocks row (variableOccurrence system j) =
      if system.sign j then
        (if row = .inl ⟨system.var j, finRotate _ rank.succ⟩ then 1 else 0)
      else (if row = variableOccurrence system j then 1 else 0) := by
  dsimp only
  have h := system.baseBlocks_variable_column (system.var j)
    (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ row
  cases hs : system.sign j <;>
    simp [variableOccurrence, variableBaseLoopWeight, variableBaseCycleWeight, hs] at h ⊢
  all_goals convert h using 1 <;> rfl

/-- A clause occurrence has its unit loop and its unit successor edge. -/
theorem baseBlocks_clause_occurrence_column (system : ClauseSystem V C M) (j : Fin M)
    (row : ClauseVertices system) :
    let rank := fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩
    system.baseBlocks row (clauseOccurrence system j) =
      (if row = clauseOccurrence system j then 1 else 0) +
      (if row = .inr ⟨system.clause j, finRotate _ rank.succ⟩ then 1 else 0) := by
  have h := system.baseBlocks_clause_column (system.clause j)
    (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ row
  simp only [clauseOccurrence, clauseBaseCycleWeight, Fin.cases_succ] at h ⊢
  convert h using 1
  rfl

/-- Selecting occurrence ports leaves a variable dummy column unchanged. -/
theorem selectedBlocks_variable_dummy_column (system : ClauseSystem V C M)
    (choice : Fin M → Fin 2) (v : Fin V) (row : ClauseVertices system) :
    system.selectedBlocks choice row (.inl ⟨v, 0⟩) = system.baseBlocks row (.inl ⟨v, 0⟩) := by
  rw [system.selectedBlocks_variable_column choice v 0 row,
    system.baseBlocks_variable_column v 0 row]
  simp [variableSelectedLoopWeight, variableSelectedCycleWeight,
    variableBaseLoopWeight, variableBaseCycleWeight]

/-- Selecting occurrence ports leaves a clause dummy column unchanged. -/
theorem selectedBlocks_clause_dummy_column (system : ClauseSystem V C M)
    (choice : Fin M → Fin 2) (c : Fin C) (row : ClauseVertices system) :
    system.selectedBlocks choice row (.inr ⟨c, 0⟩) = system.baseBlocks row (.inr ⟨c, 0⟩) := by
  rw [system.selectedBlocks_clause_column choice c 0 row, system.baseBlocks_clause_column c 0 row]
  simp [clauseSelectedCycleWeight, clauseBaseCycleWeight]

/-- Selecting port zero forces the canonical variable false-literal edge. -/
theorem selectedBlocks_variable_port_column (system : ClauseSystem V C M)
    (choice : Fin M → Fin 2) (j : Fin M) (row : ClauseVertices system) :
    system.selectedBlocks choice row (variableOccurrence system j) =
      if choice j = 0 then (if row = clausePortTarget system (j, 0) then 1 else 0)
      else system.baseBlocks row (variableOccurrence system j) := by
  change system.selectedBlocks choice row (.inl ⟨system.var j,
    (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ⟩) =
      if choice j = 0 then (if row = clausePortTarget system (j, 0) then 1 else 0)
      else system.baseBlocks row (.inl ⟨system.var j,
        (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ⟩)
  rw [system.selectedBlocks_variable_column choice (system.var j)
    (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ row,
    system.baseBlocks_variable_column (system.var j)
      (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ row]
  simp only [variableSelectedLoopWeight, variableSelectedCycleWeight,
    variableBaseLoopWeight, variableBaseCycleWeight, Fin.cases_succ, Equiv.symm_apply_apply]
  generalize choice j = port
  fin_cases port <;> cases hs : system.sign j <;>
    simp [truthPort, clausePortTarget, variableOccurrence, hs]

/-- Selecting port one forces the canonical clause occurrence loop. -/
theorem selectedBlocks_clause_port_column (system : ClauseSystem V C M)
    (choice : Fin M → Fin 2) (j : Fin M) (row : ClauseVertices system) :
    system.selectedBlocks choice row (clauseOccurrence system j) =
      if choice j = 1 then (if row = clauseOccurrence system j then 1 else 0)
      else system.baseBlocks row (clauseOccurrence system j) := by
  change system.selectedBlocks choice row (.inr ⟨system.clause j,
    (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ⟩) =
      if choice j = 1 then (if row = clauseOccurrence system j then 1 else 0)
      else system.baseBlocks row (.inr ⟨system.clause j,
        (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ⟩)
  rw [system.selectedBlocks_clause_column choice (system.clause j)
    (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ row,
    system.baseBlocks_clause_column (system.clause j)
      (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ row]
  by_cases h : choice j = 1 <;>
    simp [clauseSelectedCycleWeight, clauseBaseCycleWeight, clauseOccurrence, h]
  rfl

end Permanents.ClauseSystem
