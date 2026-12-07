import SchubertSandwich.Permanents.ValiantClauseSystem
import SchubertSandwich.Permanents.ValiantFormulaFieldsRead

/-!
# Literal occurrences of an encoded finite formula

Every flattened occurrence has an exact clause-and-literal prefix decomposition. The stream
readers recover its variable, sign and containing clause from that decomposition.
-/

namespace Permanents

open Complexity.SAT

private theorem list_position_split {α : Type*} (xs : List α) (j : ℕ) (hj : j < xs.length) :
    ∃ before after a, xs = before ++ a :: after ∧ before.length = j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
      cases j with
      | zero => exact ⟨[], xs, a, rfl, rfl⟩
      | succ j =>
          obtain ⟨before, after, b, heq, hlen⟩ := ih j (by simpa using hj)
          exact ⟨a :: before, after, b, by simp [heq], by simp [hlen]⟩

/-- Each clause index has its exact preceding and following clause lists. -/
theorem cnfClause_split (formula : CNF) (c : ℕ) (hc : c < formula.length) :
    ∃ before after clause, formula = before ++ clause :: after ∧ before.length = c :=
  list_position_split formula c hc

/-- Each occurrence is determined by the preceding clauses and preceding literals in its clause. -/
theorem cnfOccurrence_split (formula : CNF) (j : ℕ) (hj : j < formula.flatten.length) :
    ∃ beforeClauses afterClauses beforeLits afterLits l,
      formula = beforeClauses ++ (beforeLits ++ l :: afterLits) :: afterClauses ∧
      j = beforeClauses.flatten.length + beforeLits.length := by
  induction formula generalizing j with
  | nil => simp at hj
  | cons clause formula ih =>
      by_cases hclause : j < clause.length
      · obtain ⟨before, after, l, heq, hlen⟩ := list_position_split clause j hclause
        exact ⟨[], formula, before, after, l, by simp [heq], by simpa using hlen.symm⟩
      · have htail : j - clause.length < formula.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hj
          omega
        obtain ⟨beforeClauses, afterClauses, beforeLits, afterLits, l, heq, hlen⟩ :=
          ih (j - clause.length) htail
        refine ⟨clause :: beforeClauses, afterClauses, beforeLits, afterLits, l,
          by simp [heq], ?_⟩
        simp only [List.flatten_cons, List.length_append]
        omega

/-- Every parsed clause index of a typed formula lies within its clause list. -/
theorem cnfLiteralClause_lt (formula : CNF) (j : ℕ) (hj : j < formula.flatten.length) :
    cnfLiteralClause formula.encode j < formula.length := by
  obtain ⟨beforeClauses, afterClauses, beforeLits, afterLits, l, rfl, rfl⟩ :=
    cnfOccurrence_split formula j hj
  rw [(cnfLiteralFields_encode_prefix beforeClauses afterClauses beforeLits afterLits l).2.2]
  simp

/-- Variable bounds on literals give the same bounds on the encoded occurrence reader. -/
theorem cnfLiteralVariable_lt (width : ℕ) (formula : CNF)
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width)
    (j : ℕ) (hj : j < formula.flatten.length) :
    cnfLiteralVariable formula.encode j < width := by
  obtain ⟨beforeClauses, afterClauses, beforeLits, afterLits, l, heq, hindex⟩ :=
    cnfOccurrence_split formula j hj
  rw [heq, hindex,
    (cnfLiteralFields_encode_prefix beforeClauses afterClauses beforeLits afterLits l).1]
  exact hvars (beforeLits ++ l :: afterLits) (by simp [heq]) l (by simp)

/-- The occurrence readers define the finite incidence data of a bounded formula. -/
def cnfClauseSystem (width : ℕ) (formula : CNF)
    (hvars : ∀ clause ∈ formula, ∀ l ∈ clause, l.var < width) :
    ClauseSystem width formula.length formula.flatten.length where
  var j := ⟨cnfLiteralVariable formula.encode j.val,
    cnfLiteralVariable_lt width formula hvars j.val j.isLt⟩
  clause j := ⟨cnfLiteralClause formula.encode j.val, cnfLiteralClause_lt formula j.val j.isLt⟩
  sign j := cnfLiteralSign formula.encode j.val

end Permanents
