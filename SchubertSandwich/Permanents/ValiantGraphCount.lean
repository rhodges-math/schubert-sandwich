import SchubertSandwich.Permanents.ValiantBaseCorrectness
import SchubertSandwich.Permanents.ValiantGraphBlocksControlled
import SchubertSandwich.Permanents.ValiantGraphBlocksCount
import SchubertSandwich.Permanents.ValiantSubdivisionCount
import SchubertSandwich.Permanents.ValiantBooleanTally
import SchubertSandwich.Permanents.ValiantFormulaCount
import SchubertSandwich.Permanents.ValiantGraphCode

/-!
# Exact counting by the signed clause graph

Reindexing the selected columns yields the original variable and clause blocks. Summing their
consistency and satisfaction factors gives the finite formula count, multiplied by one two per XOR.
-/

namespace Permanents

open Finset

private theorem permanent_selectedClauseColumns {V C M : ℕ} (system : ClauseSystem V C M)
    (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (hvar : ∀ j : Fin M, var j.val = (system.var j).val)
    (hclause : ∀ j : Fin M, clause j.val = (system.clause j).val)
    (hsign : ∀ j : Fin M, sign j.val = system.sign j) (choice : Fin M → Fin 2) :
    Matrix.permanent (controlledColumns
      (fun row column : Fin (V + C + 2 * M) =>
        clauseBaseEntry V C M var clause sign row.val column.val)
      (fun edge : Fin (2 * M) =>
        ⟨clauseSource V C M (edge.val / 2) (edge.val % 2),
          clauseSource_lt system ⟨edge.val / 2, by have := edge.isLt; omega⟩
            ⟨edge.val % 2, Nat.mod_lt _ (by omega)⟩⟩)
      (fun edge : Fin (2 * M) =>
        ⟨clauseTarget V C M var sign (edge.val / 2) (edge.val % 2),
          clauseTarget_lt system var sign hvar hsign
            ⟨edge.val / 2, by have := edge.isLt; omega⟩
            ⟨edge.val % 2, Nat.mod_lt _ (by omega)⟩⟩)
      (subdivisionChoice M choice)) =
        (∏ v : Fin V, system.variableFactor choice v) *
          ∏ c : Fin C, system.clauseFactor choice c := by
  let e := clauseVertexEquiv system
  let A : Matrix (Fin (V + C + 2 * M)) (Fin (V + C + 2 * M)) ℤ :=
    fun row column => clauseBaseEntry V C M var clause sign row.val column.val
  let port (edge : Fin (2 * M)) : Fin M × Fin 2 :=
    (⟨edge.val / 2, by have := edge.isLt; omega⟩, ⟨edge.val % 2, Nat.mod_lt _ (by omega)⟩)
  let source := fun edge => clausePortSource system (port edge)
  let target := fun edge => clausePortTarget system (port edge)
  have hbase : A.submatrix e e = system.baseBlocks :=
    clauseBaseEntry_eq_baseBlocks system var clause sign hvar hclause hsign
  have hcolumns := controlledColumns_submatrix A e source target (subdivisionChoice M choice)
  rw [hbase, system.controlledColumns_eq_selectedBlocks choice] at hcolumns
  have hsource : e ∘ source =
      (fun edge : Fin (2 * M) =>
        (⟨clauseSource V C M (edge.val / 2) (edge.val % 2),
          clauseSource_lt system (port edge).1 (port edge).2⟩ : Fin (V + C + 2 * M))) := by
    funext edge
    apply Fin.ext
    exact (clauseSource_eq system (port edge).1 (port edge).2).symm
  have htarget : e ∘ target =
      (fun edge : Fin (2 * M) =>
        (⟨clauseTarget V C M var sign (edge.val / 2) (edge.val % 2),
          clauseTarget_lt system var sign hvar hsign (port edge).1 (port edge).2⟩ :
          Fin (V + C + 2 * M))) := by
    funext edge
    apply Fin.ext
    exact (clauseTarget_eq system var sign hvar hsign (port edge).1 (port edge).2).symm
  rw [hsource, htarget] at hcolumns
  exact (permanent_reindex _ e e).symm.trans
    ((congrArg Matrix.permanent hcolumns.symm).trans
      (system.selectedBlocks_permanent choice))

/-- The whole signed graph has precisely two covers per occurrence
for each satisfying assignment. -/
theorem permanent_clauseGraph {V C M : ℕ} (system : ClauseSystem V C M)
    (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (hvar : ∀ j : Fin M, var j.val = (system.var j).val)
    (hclause : ∀ j : Fin M, clause j.val = (system.clause j).val)
    (hsign : ∀ j : Fin M, sign j.val = system.sign j) :
    Matrix.permanent (xorSystemMatrix (V + C + 2 * M + 2 * M) M
      (subdivisionEntry (V + C + 2 * M) M (clauseBaseEntry V C M var clause sign)
        (clauseTarget V C M var sign)) (clauseSource V C M)
      (fun k p => V + C + 2 * M + 2 * k + p)) = (2 : ℤ) ^ M * system.count := by
  have hsource : ∀ k < M, ∀ p < 2, clauseSource V C M k p < V + C + 2 * M :=
    fun k hk p hp => clauseSource_lt system ⟨k, hk⟩ ⟨p, hp⟩
  have htarget : ∀ k < M, ∀ p < 2,
      clauseTarget V C M var sign k p < V + C + 2 * M :=
    fun k hk p hp => clauseTarget_lt system var sign hvar hsign ⟨k, hk⟩ ⟨p, hp⟩
  rw [permanent_subdivision_xorSystem _ _ _ _ _ hsource htarget
    (clauseSource_injective system)]
  apply congrArg ((2 : ℤ) ^ M * ·)
  calc
    _ = ∑ choice : Fin M → Fin 2, (∏ v, system.variableFactor choice v) *
        ∏ c, system.clauseFactor choice c := by
      apply sum_congr rfl
      intro choice _
      exact permanent_selectedClauseColumns system var clause sign hvar hclause hsign choice
    _ = _ := system.sum_variable_clause_factors

/-- The graph on the encoded formula has permanent `2^occurrences` times its finite SAT count. -/
theorem permanent_valiantMatrix (width : ℕ) (formula : Complexity.SAT.CNF)
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width) :
    Matrix.permanent (valiantMatrix width formula.encode) =
      (2 : ℤ) ^ formula.flatten.length * countCNF width formula := by
  let value (C M : ℕ) : ℤ := Matrix.permanent
    (xorSystemMatrix (width + C + 2 * M + 2 * M) M
      (subdivisionEntry (width + C + 2 * M) M
        (clauseBaseEntry width C M (cnfLiteralVariable formula.encode)
          (cnfLiteralClause formula.encode) (cnfLiteralSign formula.encode))
        (clauseTarget width C M (cnfLiteralVariable formula.encode)
          (cnfLiteralSign formula.encode))) (clauseSource width C M)
      (fun k p => width + C + 2 * M + 2 * k + p))
  change value (cnfClauseCount formula.encode) (cnfLiteralCount formula.encode) = _
  rw [cnfClauseCount_encode, cnfLiteralCount_encode]
  exact (permanent_clauseGraph (cnfClauseSystem width formula hvars)
    (cnfLiteralVariable formula.encode) (cnfLiteralClause formula.encode)
    (cnfLiteralSign formula.encode) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans
      (congrArg (fun count : ℕ => (2 : ℤ) ^ formula.flatten.length * count)
        (cnfClauseSystem_count width formula hvars))

/-- The signed-code oracle returns the exact scaled finite satisfying-assignment count. -/
theorem signedPermanent_valiantGraphCode (width : ℕ) (formula : Complexity.SAT.CNF)
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width) :
    signedPermanent (valiantGraphCode width formula.encode) =
      2 ^ formula.flatten.length * countCNF width formula := by
  rw [valiantGraphCode, signedPermanent_code _ (valiantMatrix_natAbs_lt width formula.encode),
    permanent_valiantMatrix width formula hvars]
  norm_cast

end Permanents
