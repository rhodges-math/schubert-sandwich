import SchubertSandwich.Permanents.ValiantFormulaCount
import SchubertSandwich.Permanents.ExactlyOneOrientations

/-! # Clause occurrences form consecutive blocks in the incidence stream

A fibre of the clause label is the contiguous block of literal occurrences of that
clause. Its numbering preserves variable values and signs.
-/

noncomputable section

namespace Permanents

open Complexity.SAT

variable {n : ℕ} (before after : CNF) (clause : Clause)
variable (h : ∀ c ∈ before ++ clause :: after, ∀ l ∈ c, l.var < n)

private abbrev clauseIndex : Fin (before ++ clause :: after).length :=
  ⟨before.length, by simp⟩

private abbrev clauseFibre :=
  {j : Fin (before ++ clause :: after).flatten.length //
    (cnfClauseSystem n (before ++ clause :: after) h).clause j = clauseIndex before after clause}

private def clauseFibreIndex (i : Fin clause.length) : clauseFibre before after clause h := by
  let j : Fin (before ++ clause :: after).flatten.length :=
    ⟨before.flatten.length + i.val, by
      have hi := i.isLt
      simp only [List.flatten_append, List.flatten_cons, List.length_append]
      omega⟩
  have hsplit : clause = clause.take i.val ++ clause[i.val] :: clause.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
  have ht : (clause.take i.val).length = i.val := by
    rw [List.length_take, min_eq_left i.isLt.le]
  have hf := cnfClauseSystem_occurrence_fields h j before after (clause.take i.val)
    (clause.drop (i.val + 1)) clause[i.val] (congrArg (fun c => before ++ c :: after) hsplit)
    (by rw [ht])
  exact ⟨j, Fin.ext hf.2.2⟩

private theorem clauseFibreIndex_val (i : Fin clause.length) :
    (clauseFibreIndex before after clause h i).val.val = before.flatten.length + i.val := rfl

private theorem clauseFibreIndex_surj :
    Function.Surjective (clauseFibreIndex before after clause h) := by
  intro j
  obtain ⟨bc, ac, bl, al, l, hformula, hindex⟩ :=
    cnfOccurrence_split (before ++ clause :: after) j.val.val j.val.isLt
  have hfields := cnfClauseSystem_occurrence_fields h j.val bc ac bl al l hformula hindex
  have hcidx : bc.length = before.length :=
    hfields.2.2.symm.trans (congrArg Fin.val j.property)
  have hc := congrArg (List.take before.length) hformula
  rw [List.take_left, List.take_left' hcidx] at hc
  rw [← hc] at hformula hindex
  have hclause : clause = bl ++ l :: al :=
    (List.cons.inj (List.append_cancel_left hformula)).1
  have hpos : bl.length < clause.length := by simp [hclause]
  refine ⟨⟨bl.length, hpos⟩, Subtype.ext (Fin.ext ?_)⟩
  exact hindex.symm

/-- Literal positions in this clause are equivalent to its fibre in the flattened stream. -/
def cnfClauseFibreEquiv : Fin clause.length ≃
    {j : Fin (before ++ clause :: after).flatten.length //
      (cnfClauseSystem n (before ++ clause :: after) h).clause j =
        clauseIndex before after clause} :=
  Equiv.ofBijective (clauseFibreIndex before after clause h) ⟨by
    intro i j he
    apply Fin.ext
    have hv := congrArg (fun k : clauseFibre before after clause h => k.val.val) he
    simpa only [clauseFibreIndex_val, Nat.add_left_cancel_iff] using hv,
    clauseFibreIndex_surj before after clause h⟩

/-- The flattened index of a clause literal is its index after the preceding clauses. -/
theorem cnfClauseFibreEquiv_val (i : Fin clause.length) :
    (cnfClauseFibreEquiv before after clause h i).val.val = before.flatten.length + i.val := rfl

/-- The clause-fibre numbering preserves the variable and sign of the literal. -/
theorem cnfClauseFibreEquiv_fields (i : Fin clause.length) :
    let system := cnfClauseSystem n (before ++ clause :: after) h
    let j := (cnfClauseFibreEquiv before after clause h i).val
    (system.var j).val = clause[i.val].var ∧ system.sign j = clause[i.val].sign := by
  have hc : clause = clause.take i.val ++ clause[i.val] :: clause.drop (i.val + 1) := by
    rw [← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
  have ht : (clause.take i.val).length = i.val := by
    rw [List.length_take, min_eq_left i.isLt.le]
  let j := (cnfClauseFibreEquiv before after clause h i).val
  have hfields := cnfClauseSystem_occurrence_fields h j before after (clause.take i.val)
    (clause.drop (i.val + 1)) clause[i.val] (congrArg (fun c => before ++ c :: after) hc)
    (by rw [cnfClauseFibreEquiv_val, ht])
  exact ⟨hfields.1, hfields.2.1⟩

/-- The number of occurrences labelled with this clause is exactly its arity. -/
theorem cnfClauseSystem_fibreCount_append :
    fibreCount (cnfClauseSystem n (before ++ clause :: after) h).clause
      (clauseIndex before after clause) = clause.length := by
  let e := (cnfClauseFibreEquiv before after clause h).symm.trans
    (Equiv.refl (Fin clause.length))
  have hc := Fintype.card_congr (e.symm.trans (fibreRankEquiv _ _))
  simpa only [Fintype.card_fin] using hc.symm

end Permanents
