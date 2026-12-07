import SchubertSandwich.Permanents.CountingCookLevinTokens

/-!
# Replacing a block of encoded clauses

Clause counts determine two suffixes of the original stream. Keeping the complementary prefix and
inserting a replacement gives a polynomial-time block splice with exact well-formed semantics.
-/

namespace Permanents

open Complexity
open Complexity.SAT

/-- Replace a consecutive block of clauses, with total behavior on malformed input streams. -/
def replaceClauseBlock (code : List Bool) (before count : ℕ)
    (replacement : List Bool) : List Bool :=
  let unread := clausesTail code before
  code.take (code.length - unread.length) ++ replacement ++ clausesTail unread count

/-- Replacing a block of clauses preserves the exact prefix and suffix encodings. -/
theorem replaceClauseBlock_encode (first middle last : CNF) (replacement : List Bool) :
    replaceClauseBlock (CNF.encode (first ++ middle ++ last)) first.length middle.length
      replacement = CNF.encode first ++ replacement ++ CNF.encode last := by
  have hfirst : clausesTail (CNF.encode (first ++ middle ++ last)) first.length =
      CNF.encode (middle ++ last) := by
    simpa only [List.append_assoc, List.drop_left] using
      clausesTail_encode (first ++ (middle ++ last)) first.length
        (by simp only [List.length_append]; omega)
  have hmiddle : clausesTail (CNF.encode (middle ++ last)) middle.length = CNF.encode last := by
    simpa only [List.drop_left] using clausesTail_encode (middle ++ last) middle.length
      (by simp only [List.length_append]; omega)
  rw [replaceClauseBlock, hfirst, hmiddle]
  simp only [CNF.encode_append, List.length_append]
  have hlength : (CNF.encode first).length + (CNF.encode middle).length +
      (CNF.encode last).length - ((CNF.encode middle).length + (CNF.encode last).length) =
        (CNF.encode first).length := by omega
  rw [hlength]
  simp only [List.append_assoc, List.take_append_length]

/-- Effective clause counts and an effective replacement give a polynomial-time stream splice. -/
theorem replaceClauseBlock_mem_FP {code replacement : List Bool → List Bool}
    {before count : List Bool → ℕ} (hcode : code ∈ FP) (hreplacement : replacement ∈ FP)
    (hbefore : UnaryFn before) (hcount : UnaryFn count) :
    (fun z => replaceClauseBlock (code z) (before z) (count z) (replacement z)) ∈ FP := by
  have hunread := clausesTail_mem_FP hcode hbefore
  have hprefix := take_mem_FP hcode ((UnaryFn.length hcode).sub (UnaryFn.length hunread))
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hprefix hreplacement)
    (clausesTail_mem_FP hunread hcount)

end Permanents
