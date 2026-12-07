import SchubertSandwich.Permanents.OrientationUnusedIndex
import SchubertSandwich.Permanents.OrientationPairIndex
import SchubertSandwich.Permanents.ExactlyOneOrientationSize

/-! # Consecutive vertex and edge blocks for the labelled graph

Each finite constructor occupies its specified consecutive address block. Pair and unused-variable
numberings determine the within-block addresses, without changing the graph's vertices or edges.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {variableCount clauseCount occurrenceCount : ℕ}

private def boolBlockNumbering (count : ℕ) : Fin count × Bool ≃ Fin (2 * count) :=
  ((Equiv.refl (Fin count)).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm count 2)))

private def fourBlockNumbering (a b c d : ℕ) :
    (Fin a ⊕ (Fin b ⊕ (Fin c ⊕ Fin d))) ≃ Fin (a + (b + (c + d))) :=
  ((Equiv.refl (Fin a)).sumCongr
    (((Equiv.refl (Fin b)).sumCongr
      (finSumFinEquiv : Fin c ⊕ Fin d ≃ Fin (c + d))).trans finSumFinEquiv)).trans
    finSumFinEquiv

private theorem pairCount_eq_card
    (system : ClauseSystem variableCount clauseCount occurrenceCount) :
    system.variablePairCount = Nat.card system.VariablePair := by
  change _ = Nat.card (Σ var : Fin variableCount, Fin (max (fibreCount system.var var) 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, variablePairCount]

private def vertexBlocks (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :
    system.OrientationVertex segments ≃
      (Fin (2 * clauseCount) ⊕ (Fin (2 * system.variablePairCount) ⊕
        (Fin (system.variablePairCount * (segments - 1)) ⊕
          Fin (Nat.card system.UnusedVariable)))) :=
  (boolBlockNumbering clauseCount).sumCongr
    ((((system.variablePairNumbering).prodCongr (Equiv.refl Bool)).trans
      (boolBlockNumbering system.variablePairCount)).sumCongr
        ((((system.variablePairNumbering).prodCongr (Equiv.refl (Fin (segments - 1)))).trans
          finProdFinEquiv).sumCongr system.unusedVariableNumbering))

/-- Number the vertex constructors in constraint, endpoint, interior and unused blocks. -/
def orientationVertexNumbering
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ) :
    system.OrientationVertex segments ≃ Fin (Nat.card (system.OrientationVertex segments)) :=
  (vertexBlocks system segments).trans ((fourBlockNumbering _ _ _ _).trans (finCongr (by
    rw [card_orientationVertex, ← pairCount_eq_card]
    omega)))

private def pathEdgeBlock (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :
    ((system.VariablePair × Fin segments) × Bool) ≃ Fin (2 * segments * system.variablePairCount) :=
  ((((system.variablePairNumbering).prodCongr (Equiv.refl (Fin segments))).trans
    finProdFinEquiv).prodCongr (Equiv.refl Bool)).trans
      ((boolBlockNumbering (system.variablePairCount * segments)).trans (finCongr (by ring)))

private def edgeBlocks (system : ClauseSystem variableCount clauseCount occurrenceCount)
    (segments : ℕ) :
    system.OrientationEdge segments ≃
      (Fin (2 * segments * system.variablePairCount) ⊕
        (Fin system.variablePairCount ⊕ (Fin (2 * occurrenceCount) ⊕
          Fin (2 * Nat.card system.UnusedVariable)))) :=
  (pathEdgeBlock system segments).sumCongr
    ((system.variablePairNumbering).sumCongr
      ((boolBlockNumbering occurrenceCount).sumCongr
        (((system.unusedVariableNumbering).prodCongr (Equiv.refl Bool)).trans
          (boolBlockNumbering (Nat.card system.UnusedVariable)))))

/-- Number the doubled, cyclic, occurrence and unused labelled edge blocks consecutively. -/
def orientationEdgeNumbering
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ) :
    system.OrientationEdge segments ≃ Fin (Nat.card (system.OrientationEdge segments)) :=
  (edgeBlocks system segments).trans ((fourBlockNumbering _ _ _ _).trans (finCongr (by
    rw [card_orientationEdge, ← pairCount_eq_card]
    omega)))

private theorem boolBlockNumbering_val (count : ℕ) (index : Fin count) (side : Bool) :
    (boolBlockNumbering count (index, side)).val = 2 * index.val + side.toNat := by
  change (finTwoEquiv.symm side).val + 2 * index.val = _
  cases side <;> simp [finTwoEquiv, Nat.add_comm]

/-- A constraint side has address twice its clause ordinal plus its side bit. -/
theorem orientationVertexNumbering_constraint
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (clause : Fin clauseCount) (side : Bool) :
    (system.orientationVertexNumbering segments (.inl (clause, side))).val =
      2 * clause.val + side.toNat := boolBlockNumbering_val _ _ _

/-- Pair endpoint addresses follow the constraint block. -/
theorem orientationVertexNumbering_pair
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (side : Bool) :
    (system.orientationVertexNumbering segments (.inr (.inl (pair, side)))).val =
      2 * clauseCount + 2 * system.variablePairIndex pair + side.toNat := by
  change 2 * clauseCount +
    (boolBlockNumbering system.variablePairCount (system.variablePairNumbering pair, side)).val = _
  rw [boolBlockNumbering_val, variablePairNumbering_val]
  omega

/-- Internal vertices are numbered by their pair and their zero-based internal level. -/
theorem orientationVertexNumbering_internal
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (level : Fin (segments - 1)) :
    (system.orientationVertexNumbering segments (.inr (.inr (.inl (pair, level))))).val =
      2 * clauseCount + 2 * system.variablePairCount +
        system.variablePairIndex pair * (segments - 1) + level.val := by
  change 2 * clauseCount + (2 * system.variablePairCount +
    (level.val + (segments - 1) * (system.variablePairNumbering pair).val)) = _
  rw [variablePairNumbering_val]
  ring

/-- Unused-variable vertices occupy the final block in increasing variable order. -/
theorem orientationVertexNumbering_unused
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (var : system.UnusedVariable) :
    (system.orientationVertexNumbering segments (.inr (.inr (.inr var)))).val =
      2 * clauseCount + 2 * system.variablePairCount + system.variablePairCount * (segments - 1) +
        (system.unusedVariableNumbering var).val := by
  change 2 * clauseCount + (2 * system.variablePairCount +
    (system.variablePairCount * (segments - 1) + (system.unusedVariableNumbering var).val)) = _
  omega

/-- A doubled edge address records its pair, segment and separate parallel-edge bit. -/
theorem orientationEdgeNumbering_path
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) (segment : Fin segments) (parallel : Bool) :
    (system.orientationEdgeNumbering segments (.inl ((pair, segment), parallel))).val =
      2 * segments * system.variablePairIndex pair + 2 * segment.val + parallel.toNat := by
  change (boolBlockNumbering (system.variablePairCount * segments)
    (finProdFinEquiv (system.variablePairNumbering pair, segment), parallel)).val = _
  rw [boolBlockNumbering_val]
  change 2 * (segment.val + segments * (system.variablePairNumbering pair).val) + parallel.toNat = _
  rw [variablePairNumbering_val]
  ring

/-- Cyclic linking edges follow all doubled path edges. -/
theorem orientationEdgeNumbering_cyclic
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (pair : system.VariablePair) :
    (system.orientationEdgeNumbering segments (.inr (.inl pair))).val =
      2 * segments * system.variablePairCount + system.variablePairIndex pair := by
  change 2 * segments * system.variablePairCount + (system.variablePairNumbering pair).val = _
  rw [variablePairNumbering_val]

/-- Occurrence incidences retain occurrence order and their A/B side bit. -/
theorem orientationEdgeNumbering_occurrence
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (occurrence : Fin occurrenceCount) (side : Bool) :
    (system.orientationEdgeNumbering segments (.inr (.inr (.inl (occurrence, side))))).val =
      2 * segments * system.variablePairCount + system.variablePairCount +
        2 * occurrence.val + side.toNat := by
  change 2 * segments * system.variablePairCount + (system.variablePairCount +
    (boolBlockNumbering occurrenceCount (occurrence, side)).val) = _
  rw [boolBlockNumbering_val]
  omega

/-- The final incidence block follows increasing unused-variable order. -/
theorem orientationEdgeNumbering_unused
    (system : ClauseSystem variableCount clauseCount occurrenceCount) (segments : ℕ)
    (var : system.UnusedVariable) (side : Bool) :
    (system.orientationEdgeNumbering segments (.inr (.inr (.inr (var, side))))).val =
      2 * segments * system.variablePairCount + system.variablePairCount + 2 * occurrenceCount +
        2 * (system.unusedVariableNumbering var).val + side.toNat := by
  change 2 * segments * system.variablePairCount + (system.variablePairCount +
    (2 * occurrenceCount + (boolBlockNumbering (Nat.card system.UnusedVariable)
      (system.unusedVariableNumbering var, side)).val)) = _
  rw [boolBlockNumbering_val]
  omega

end Permanents.ClauseSystem
