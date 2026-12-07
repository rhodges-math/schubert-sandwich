import SchubertSandwich.Permanents.ValiantFormulaIncidence
import SchubertSandwich.Permanents.CountingCookLevinPadding

/-!
# The assignment count of the clause-incidence system

The occurrence stream and the typed formula evaluate the same literals in each clause. Their
finite satisfying assignments therefore coincide, including unused declared variables.
-/

noncomputable section

namespace Permanents

open scoped Classical

open Complexity.SAT

/-- The three incidence fields of an occurrence are read from its clause and literal prefix. -/
theorem cnfClauseSystem_occurrence_fields {width : ℕ} {formula : CNF}
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width)
    (j : Fin formula.flatten.length)
    (beforeClauses afterClauses : CNF) (beforeLits afterLits : Clause) (l : Lit)
    (hformula : formula = beforeClauses ++ (beforeLits ++ l :: afterLits) :: afterClauses)
    (hindex : j.val = beforeClauses.flatten.length + beforeLits.length) :
    ((cnfClauseSystem width formula hvars).var j).val = l.var ∧
      (cnfClauseSystem width formula hvars).sign j = l.sign ∧
      ((cnfClauseSystem width formula hvars).clause j).val = beforeClauses.length := by
  change cnfLiteralVariable formula.encode j.val = l.var ∧
    cnfLiteralSign formula.encode j.val = l.sign ∧
      cnfLiteralClause formula.encode j.val = beforeClauses.length
  simpa only [← hformula, ← hindex] using
    cnfLiteralFields_encode_prefix beforeClauses afterClauses beforeLits afterLits l

/-- A literal evaluated on serialized finite bits agrees with its signed variable value. -/
theorem finiteLiteral_value {width : ℕ} (assignment : Fin width → Bool) (l : Lit)
    (hl : l.var < width) :
    Lit.eval (List.ofFn assignment) l = true ↔ assignment ⟨l.var, hl⟩ = l.sign := by
  simp [Lit.eval, Assignment.get, hl]

private theorem clause_satisfied_iff {width : ℕ} (formula : CNF)
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width)
    (assignment : Fin width → Bool) (c : Fin formula.length) :
    (∃ j, (cnfClauseSystem width formula hvars).clause j = c ∧
      assignment ((cnfClauseSystem width formula hvars).var j) =
        (cnfClauseSystem width formula hvars).sign j) ↔
      Clause.eval (List.ofFn assignment) formula[c.val] = true := by
  constructor
  · rintro ⟨j, hclause, hvalue⟩
    obtain ⟨beforeClauses, afterClauses, beforeLits, afterLits, l, hformula, hindex⟩ :=
      cnfOccurrence_split formula j.val j.isLt
    obtain ⟨hv, hs, hc⟩ := cnfClauseSystem_occurrence_fields hvars j _ _ _ _ l hformula hindex
    have hclauseIndex : beforeClauses.length = c.val :=
      hc.symm.trans (congrArg Fin.val hclause)
    have hget : formula[c.val]? = some (beforeLits ++ l :: afterLits) := by
      exact (congrArg₂ (fun xs : CNF => fun i : ℕ => xs[i]?) hformula
        hclauseIndex.symm).trans (by simp)
    have hclauseEq : formula[c.val] = beforeLits ++ l :: afterLits :=
      Option.some.inj ((List.getElem?_eq_getElem c.isLt).symm.trans hget)
    have hl : l.var < width := hvars (beforeLits ++ l :: afterLits) (by simp [hformula]) l (by simp)
    have hvar : (cnfClauseSystem width formula hvars).var j = ⟨l.var, hl⟩ := Fin.ext hv
    rw [Clause.eval, List.any_eq_true, hclauseEq]
    refine ⟨l, by simp, (finiteLiteral_value assignment l hl).mpr ?_⟩
    exact (congrArg assignment hvar.symm).trans (hvalue.trans hs)
  · intro hclause
    obtain ⟨beforeClauses, afterClauses, clause, hformula, hindex⟩ :=
      cnfClause_split formula c.val c.isLt
    have hget : formula[c.val]? = some clause := by
      exact (congrArg₂ (fun xs : CNF => fun i : ℕ => xs[i]?) hformula
        hindex.symm).trans (by simp)
    have hclauseEq : formula[c.val] = clause :=
      Option.some.inj ((List.getElem?_eq_getElem c.isLt).symm.trans hget)
    rw [Clause.eval, List.any_eq_true, hclauseEq] at hclause
    obtain ⟨l, hlmem, hlvalue⟩ := hclause
    obtain ⟨beforeLits, afterLits, rfl, _⟩ := List.eq_append_cons_of_mem hlmem
    have hj : beforeClauses.flatten.length + beforeLits.length < formula.flatten.length := by
      rw [hformula]
      simp only [List.flatten_append, List.flatten_cons, List.length_append,
        List.length_cons]
      omega
    let j : Fin formula.flatten.length :=
      ⟨beforeClauses.flatten.length + beforeLits.length, hj⟩
    obtain ⟨hv, hs, hc⟩ := cnfClauseSystem_occurrence_fields hvars j _ _ _ _ l hformula rfl
    have hl : l.var < width := hvars (beforeLits ++ l :: afterLits) (by simp [hformula]) l (by simp)
    have hvar : (cnfClauseSystem width formula hvars).var j = ⟨l.var, hl⟩ := Fin.ext hv
    refine ⟨j, Fin.ext (hc.trans hindex), ?_⟩
    exact (congrArg assignment hvar).trans
      (((finiteLiteral_value assignment l hl).mp hlvalue).trans hs.symm)

/-- Incidence satisfaction agrees with evaluating the encoded formula on the same finite bits. -/
theorem cnfClauseSystem_satisfies (width : ℕ) (formula : CNF)
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width)
    (assignment : Fin width → Bool) :
    (cnfClauseSystem width formula hvars).Satisfies assignment ↔
      CNF.eval (List.ofFn assignment) formula = true := by
  change (∀ c, _) ↔ _
  simp_rw [clause_satisfied_iff formula hvars assignment]
  rw [CNF.eval, List.all_eq_true]
  constructor
  · intro h clause hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact h ⟨c, hc⟩
  · intro h c
    exact h formula[c.val] (List.getElem_mem c.isLt)

/-- The bounded formula and its occurrence-incidence system have exactly the same count. -/
theorem cnfClauseSystem_count (width : ℕ) (formula : CNF)
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width) :
    (cnfClauseSystem width formula hvars).count = countCNF width formula := by
  unfold ClauseSystem.count countCNF FiniteSatisfyingAssignment
  exact Fintype.card_congr (Equiv.subtypeEquivRight
    (cnfClauseSystem_satisfies width formula hvars))

end Permanents
