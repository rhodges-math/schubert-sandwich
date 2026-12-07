import SchubertSandwich.Permanents.ValiantClauseSystem
import SchubertSandwich.Permanents.ValiantOccurrenceRanks
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Vertex positions for the variable and clause cycles

Each labelled fibre has a dummy vertex followed by its occurrences in increasing order. The
vertex equivalence places the variable dummies, clause dummies and two occurrence copies in blocks.
-/

namespace Permanents

/-- Ordered fibre vertices are the disjoint union of their dummy labels and occurrence indices. -/
def fibreVertexEquiv {m n : ℕ} (label : Fin m → Fin n) :
    (Σ v : Fin n, Fin (fibreCount label v + 1)) ≃ Fin n ⊕ Fin m :=
  ((Equiv.sigmaCongrRight fun v => ((finSuccEquiv (fibreCount label v)).trans
      (Equiv.optionEquivSumPUnit.{0, 0} _)).trans (Equiv.sumComm _ _)).trans
    (Equiv.sigmaSumDistrib (fun _ => PUnit.{1}) (fun v => Fin (fibreCount label v)))).trans
    (Equiv.sumCongr (Equiv.sigmaPUnit _) ((Equiv.sigmaCongrRight fun v =>
      (fibreRankEquiv label v).symm).trans (Equiv.sigmaFiberEquiv label)))

/-- The zero position of each fibre maps to its dummy label. -/
theorem fibreVertexEquiv_zero {m n : ℕ} (label : Fin m → Fin n) (v : Fin n) :
    fibreVertexEquiv label ⟨v, 0⟩ = .inl v := by
  simp [fibreVertexEquiv, finSuccEquiv_zero, Equiv.optionEquivSumPUnit_none,
    Equiv.sigmaSumDistrib, Equiv.sumComm, Equiv.sigmaPUnit]

/-- A positive fibre position maps to the occurrence of the preceding rank. -/
theorem fibreVertexEquiv_succ {m n : ℕ} (label : Fin m → Fin n) (v : Fin n)
    (rank : Fin (fibreCount label v)) :
    fibreVertexEquiv label ⟨v, rank.succ⟩ =
      .inr ((fibreRankEquiv label v).symm rank).val := by
  simp [fibreVertexEquiv, finSuccEquiv_succ, Equiv.optionEquivSumPUnit_some,
    Equiv.sigmaSumDistrib, Equiv.sumComm, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]

/-- The successor of an occurrence rank maps back to that occurrence. -/
theorem fibreVertexEquiv_occurrence {m n : ℕ} (label : Fin m → Fin n) (j : Fin m) :
    fibreVertexEquiv label
      ⟨label j, (fibreRankEquiv label (label j) ⟨j, rfl⟩).succ⟩ = .inr j := by
  simp [fibreVertexEquiv, finSuccEquiv_succ, Equiv.optionEquivSumPUnit_some,
    Equiv.sigmaSumDistrib, Equiv.sumComm, Equiv.sigmaFiberEquiv,
    Equiv.sigmaCongrRight]

/-- The disjoint variable and clause cycle vertices of a finite clause system. -/
abbrev ClauseVertices {V C M : ℕ} (system : ClauseSystem V C M) :=
  (Σ v : Fin V, Fin (fibreCount system.var v + 1)) ⊕
    (Σ c : Fin C, Fin (fibreCount system.clause c + 1))

/-- Flat vertex positions have one block per dummy kind and one block per occurrence copy. -/
def clauseVertexEquiv {V C M : ℕ} (system : ClauseSystem V C M) :
    ClauseVertices system ≃ Fin (V + C + 2 * M) :=
  (((Equiv.sumCongr (fibreVertexEquiv system.var) (fibreVertexEquiv system.clause)).trans
    (Equiv.sumSumSumComm (Fin V) (Fin M) (Fin C) (Fin M))).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Variable dummies occupy the first block. -/
theorem clauseVertexEquiv_variable_zero {V C M : ℕ} (system : ClauseSystem V C M) (v : Fin V) :
    (clauseVertexEquiv system (.inl ⟨v, 0⟩)).val = v.val := by
  simp [clauseVertexEquiv, fibreVertexEquiv_zero]

/-- Clause dummies follow the variable dummies. -/
theorem clauseVertexEquiv_clause_zero {V C M : ℕ} (system : ClauseSystem V C M) (c : Fin C) :
    (clauseVertexEquiv system (.inr ⟨c, 0⟩)).val = V + c.val := by
  simp [clauseVertexEquiv, fibreVertexEquiv_zero]

/-- The variable copy of each occurrence follows all dummy vertices. -/
theorem clauseVertexEquiv_variable_occurrence {V C M : ℕ} (system : ClauseSystem V C M)
    (j : Fin M) :
    (clauseVertexEquiv system (.inl
      ⟨system.var j, (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ⟩)).val =
      V + C + j.val := by
  simp [clauseVertexEquiv, fibreVertexEquiv_occurrence]

/-- The clause copy of each occurrence occupies the last block. -/
theorem clauseVertexEquiv_clause_occurrence {V C M : ℕ} (system : ClauseSystem V C M)
    (j : Fin M) :
    (clauseVertexEquiv system (.inr
      ⟨system.clause j, (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ⟩)).val =
      V + C + (M + j.val) := by
  simp [clauseVertexEquiv, fibreVertexEquiv_occurrence, Nat.add_comm]

end Permanents
