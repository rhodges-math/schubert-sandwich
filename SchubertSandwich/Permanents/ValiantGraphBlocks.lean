import SchubertSandwich.Permanents.ValiantCycleWeights
import SchubertSandwich.Permanents.ValiantPorts
import Mathlib.Data.Matrix.Block

/-! # The original variable and clause blocks

The original vertices are the disjoint variable and clause fibres. Within each fibre
the loop-and-successor component determines the column; distinct fibres have zero entries.
-/

namespace Permanents

private theorem block_loopCycle_column {κ R : Type*} {α : κ → Type*} [DecidableEq κ]
    [∀ k, DecidableEq (α k)] [AddZeroClass R] (σ : ∀ k, Equiv.Perm (α k))
    (loop cycle : ∀ k, α k → R) (row : Sigma α) (v : κ) (col : α v) :
    Matrix.blockDiagonal' (fun k => loopCycleMatrix (σ k) (loop k) (cycle k)) row ⟨v, col⟩ =
      (if row = ⟨v, col⟩ then loop v col else 0) +
      (if row = ⟨v, σ v col⟩ then cycle v col else 0) := by
  rcases row with ⟨w, i⟩
  by_cases h : w = v
  · subst w
    calc
      _ = loopCycleMatrix (σ v) (loop v) (cycle v) i col :=
        Matrix.blockDiagonal'_apply_eq (fun k => loopCycleMatrix (σ k) (loop k) (cycle k)) v i col
      _ = _ := by simp [loopCycleMatrix, eq_comm]
  · have hfirst : (⟨w, i⟩ : Sigma α) ≠ ⟨v, col⟩ :=
      fun he => h (congrArg Sigma.fst he)
    have hsecond : (⟨w, i⟩ : Sigma α) ≠ ⟨v, σ v col⟩ :=
      fun he => h (congrArg Sigma.fst he)
    calc
      _ = 0 := Matrix.blockDiagonal'_apply_ne
        (fun k => loopCycleMatrix (σ k) (loop k) (cycle k)) i col h
      _ = _ := by simp [hfirst, hsecond]

namespace ClauseSystem

variable {V C M : ℕ}

/-- The unselected variable and clause component matrices on the original typed vertices. -/
def baseBlocks (system : ClauseSystem V C M) :
    Matrix (ClauseVertices system) (ClauseVertices system) ℤ :=
  Matrix.fromBlocks (Matrix.blockDiagonal' system.variableBaseMatrix) 0 0
    (Matrix.blockDiagonal' system.clauseBaseMatrix)

/-- The variable and clause component matrices after selecting one port per occurrence. -/
def selectedBlocks (system : ClauseSystem V C M) (choice : Fin M → Fin 2) :
    Matrix (ClauseVertices system) (ClauseVertices system) ℤ :=
  Matrix.fromBlocks (Matrix.blockDiagonal' (system.variableSelectedMatrix choice)) 0 0
    (Matrix.blockDiagonal' (system.clauseSelectedMatrix choice))

/-- A variable base column has its loop and successor contributions in that same fibre. -/
theorem baseBlocks_variable_column (system : ClauseSystem V C M) (v : Fin V)
    (col : Fin (fibreCount system.var v + 1)) (row : ClauseVertices system) :
    system.baseBlocks row (.inl ⟨v, col⟩) =
      (if row = .inl ⟨v, col⟩ then system.variableBaseLoopWeight v col else 0) +
      (if row = .inl ⟨v, finRotate _ col⟩ then system.variableBaseCycleWeight v col else 0) := by
  cases row with
  | inl row =>
    change Matrix.blockDiagonal' (fun k : Fin V => loopCycleMatrix
      (finRotate (fibreCount system.var k + 1))
      (system.variableBaseLoopWeight k) (system.variableBaseCycleWeight k)) row ⟨v, col⟩ = _
    simpa only [Sum.inl.injEq] using block_loopCycle_column
        (fun v : Fin V => finRotate (fibreCount system.var v + 1))
        system.variableBaseLoopWeight system.variableBaseCycleWeight row v col
  | inr row => simp [baseBlocks, Matrix.fromBlocks]

/-- A selected variable column keeps its two permitted truth-value contributions. -/
theorem selectedBlocks_variable_column (system : ClauseSystem V C M) (choice : Fin M → Fin 2)
    (v : Fin V) (col : Fin (fibreCount system.var v + 1)) (row : ClauseVertices system) :
    system.selectedBlocks choice row (.inl ⟨v, col⟩) =
      (if row = .inl ⟨v, col⟩ then system.variableSelectedLoopWeight choice v col else 0) +
      (if row = .inl ⟨v, finRotate _ col⟩ then
        system.variableSelectedCycleWeight choice v col else 0) := by
  cases row with
  | inl row =>
    change Matrix.blockDiagonal' (fun k : Fin V => loopCycleMatrix
      (finRotate (fibreCount system.var k + 1))
      (system.variableSelectedLoopWeight choice k)
      (system.variableSelectedCycleWeight choice k)) row ⟨v, col⟩ = _
    simpa only [Sum.inl.injEq] using block_loopCycle_column
        (fun v : Fin V => finRotate (fibreCount system.var v + 1))
        (system.variableSelectedLoopWeight choice) (system.variableSelectedCycleWeight choice)
        row v col
  | inr row => simp [selectedBlocks, Matrix.fromBlocks]

/-- A clause base column has its unit loop and signed successor contribution. -/
theorem baseBlocks_clause_column (system : ClauseSystem V C M) (c : Fin C)
    (col : Fin (fibreCount system.clause c + 1)) (row : ClauseVertices system) :
    system.baseBlocks row (.inr ⟨c, col⟩) =
      (if row = .inr ⟨c, col⟩ then 1 else 0) +
      (if row = .inr ⟨c, finRotate _ col⟩ then system.clauseBaseCycleWeight c col else 0) := by
  cases row with
  | inl row => simp [baseBlocks, Matrix.fromBlocks]
  | inr row =>
    change Matrix.blockDiagonal' (fun k : Fin C => loopCycleMatrix
      (finRotate (fibreCount system.clause k + 1)) (fun _ => (1 : ℤ))
      (system.clauseBaseCycleWeight k)) row ⟨c, col⟩ = _
    simpa only [Sum.inr.injEq] using block_loopCycle_column
        (fun c : Fin C => finRotate (fibreCount system.clause c + 1))
        (fun _ _ => (1 : ℤ)) system.clauseBaseCycleWeight row c col

/-- A selected clause column keeps its loop and its uncut signed successor contribution. -/
theorem selectedBlocks_clause_column (system : ClauseSystem V C M) (choice : Fin M → Fin 2)
    (c : Fin C) (col : Fin (fibreCount system.clause c + 1)) (row : ClauseVertices system) :
    system.selectedBlocks choice row (.inr ⟨c, col⟩) =
      (if row = .inr ⟨c, col⟩ then 1 else 0) +
      (if row = .inr ⟨c, finRotate _ col⟩ then
        system.clauseSelectedCycleWeight choice c col else 0) := by
  cases row with
  | inl row => simp [selectedBlocks, Matrix.fromBlocks]
  | inr row =>
    change Matrix.blockDiagonal' (fun k : Fin C => loopCycleMatrix
      (finRotate (fibreCount system.clause k + 1)) (fun _ => (1 : ℤ))
      (system.clauseSelectedCycleWeight choice k)) row ⟨c, col⟩ = _
    simpa only [Sum.inr.injEq] using block_loopCycle_column
        (fun c : Fin C => finRotate (fibreCount system.clause c + 1))
        (fun _ _ => (1 : ℤ)) (system.clauseSelectedCycleWeight choice) row c col

end ClauseSystem

end Permanents
