import SchubertSandwich.Permanents.ValiantCyclePositions

/-!
# Flat coordinates of the marked cycle edges

The bounded occurrence searches compute the same successors as the finite cycle permutations.
Consequently the natural source and target callbacks recover the typed marked edges exactly.
-/

namespace Permanents

/-- The first variable successor is its first occurrence, or its own dummy when the fibre is
empty. -/
theorem clauseVertexEquiv_variable_first {V C M : ℕ} (system : ClauseSystem V C M)
    (raw : ℕ → ℕ) (hraw : ∀ j : Fin M, raw j.val = (system.var j).val) (v : Fin V) :
    (clauseVertexEquiv system (.inl ⟨v, finRotate _ 0⟩)).val =
      let next := nextFibreOccurrence M raw v.val 0
      if next < M then V + C + next else v.val := by
  dsimp only
  rw [nextFibreOccurrence_first system.var raw hraw v]
  simp only [fibreOccurrenceAt_lt_iff]
  convert clauseVertexEquiv_variable_rotate system v 0 using 1; rfl

/-- The first clause successor is its first occurrence, or its dummy for an empty clause. -/
theorem clauseVertexEquiv_clause_first {V C M : ℕ} (system : ClauseSystem V C M)
    (raw : ℕ → ℕ) (hraw : ∀ j : Fin M, raw j.val = (system.clause j).val) (c : Fin C) :
    (clauseVertexEquiv system (.inr ⟨c, finRotate _ 0⟩)).val =
      let next := nextFibreOccurrence M raw c.val 0
      if next < M then V + C + M + next else V + c.val := by
  dsimp only
  rw [nextFibreOccurrence_first system.clause raw hraw c]
  simp only [fibreOccurrenceAt_lt_iff]
  convert clauseVertexEquiv_clause_rotate system c 0 using 1; rfl

/-- The variable successor search agrees with rotating the occurrence's ranked vertex. -/
theorem clauseVertexEquiv_variable_next {V C M : ℕ} (system : ClauseSystem V C M)
    (raw : ℕ → ℕ) (hraw : ∀ j : Fin M, raw j.val = (system.var j).val) (j : Fin M) :
    (clauseVertexEquiv system (.inl ⟨system.var j, finRotate _
      (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ⟩)).val =
        variableNextVertex V C M raw j.val := by
  rw [variableNextVertex, hraw j, nextFibreOccurrence_succ system.var raw hraw j]
  simpa only [Fin.val_succ, fibreRankEquiv_apply, fibreOccurrenceAt_lt_iff] using
    clauseVertexEquiv_variable_rotate system (system.var j)
      (fibreRankEquiv system.var (system.var j) ⟨j, rfl⟩).succ

/-- The clause successor search agrees with rotating the occurrence's ranked vertex. -/
theorem clauseVertexEquiv_clause_next {V C M : ℕ} (system : ClauseSystem V C M)
    (raw : ℕ → ℕ) (hraw : ∀ j : Fin M, raw j.val = (system.clause j).val) (j : Fin M) :
    (clauseVertexEquiv system (.inr ⟨system.clause j, finRotate _
      (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ⟩)).val =
        clauseNextVertex V C M raw j.val := by
  rw [clauseNextVertex, hraw j, nextFibreOccurrence_succ system.clause raw hraw j]
  simpa only [Fin.val_succ, fibreRankEquiv_apply, fibreOccurrenceAt_lt_iff] using
    clauseVertexEquiv_clause_rotate system (system.clause j)
      (fibreRankEquiv system.clause (system.clause j) ⟨j, rfl⟩).succ

/-- The natural source callback gives the flat position of the typed marked source. -/
theorem clauseSource_eq {V C M : ℕ} (system : ClauseSystem V C M) (j : Fin M) (p : Fin 2) :
    clauseSource V C M j.val p.val =
      (clauseVertexEquiv system (clausePortSource system (j, p))).val := by
  rw [clausePortSource_val]
  fin_cases p <;> simp [clauseSource, Nat.add_assoc]

/-- Natural target callbacks recover the marked false-variable edge and the marked clause loop. -/
theorem clauseTarget_eq {V C M : ℕ} (system : ClauseSystem V C M)
    (raw : ℕ → ℕ) (sign : ℕ → Bool)
    (hraw : ∀ j : Fin M, raw j.val = (system.var j).val)
    (hsign : ∀ j : Fin M, sign j.val = system.sign j) (j : Fin M) (p : Fin 2) :
    clauseTarget V C M raw sign j.val p.val =
      (clauseVertexEquiv system (clausePortTarget system (j, p))).val := by
  fin_cases p
  · simp only [clauseTarget, clausePortTarget, ↓reduceIte, hsign j]
    cases hs : system.sign j
    · exact (clauseVertexEquiv_variable_next system raw hraw j).symm
    · exact (clauseVertexEquiv_variable_occurrence system j).symm
  · change V + C + M + j.val =
      (clauseVertexEquiv system (clauseOccurrence system j)).val
    exact (by omega : V + C + M + j.val = V + C + (M + j.val)).trans
      (clauseVertexEquiv_clause_occurrence system j).symm

/-- Every marked source lies among the original cycle vertices. -/
theorem clauseSource_lt {V C M : ℕ} (system : ClauseSystem V C M) (j : Fin M) (p : Fin 2) :
    clauseSource V C M j.val p.val < V + C + 2 * M := by
  rw [clauseSource_eq system j p]
  exact (clauseVertexEquiv system (clausePortSource system (j, p))).isLt

/-- Every marked target lies among the original cycle vertices when its labels agree. -/
theorem clauseTarget_lt {V C M : ℕ} (system : ClauseSystem V C M)
    (raw : ℕ → ℕ) (sign : ℕ → Bool)
    (hraw : ∀ j : Fin M, raw j.val = (system.var j).val)
    (hsign : ∀ j : Fin M, sign j.val = system.sign j) (j : Fin M) (p : Fin 2) :
    clauseTarget V C M raw sign j.val p.val < V + C + 2 * M := by
  rw [clauseTarget_eq system raw sign hraw hsign j p]
  exact (clauseVertexEquiv system (clausePortTarget system (j, p))).isLt

/-- Natural marked-source positions are distinct for distinct occurrence-port pairs. -/
theorem clauseSource_injective {V C M : ℕ} (system : ClauseSystem V C M) :
    Function.Injective (fun pair : Fin M × Fin 2 => clauseSource V C M pair.1.val pair.2.val) := by
  intro first second heq
  apply clausePortSource_injective system
  apply (clauseVertexEquiv system).injective
  apply Fin.ext
  exact (clauseSource_eq system first.1 first.2).symm.trans
    (heq.trans (clauseSource_eq system second.1 second.2))

end Permanents
