import SchubertSandwich.Permanents.ValiantFormulaFields

/-! # Aligned tokens in an encoded SAT formula -/

namespace Permanents

open Complexity.SAT

/-- The complete aligned tokens of a bitstring, omitting any final unpaired bit. -/
def cnfTokens (code : List Bool) : List (Bool × Bool) :=
  (List.range (code.length / 2)).map (cnfTokenAt code)

/-- The token list has one entry for each complete pair of bits. -/
theorem length_cnfTokens (code : List Bool) : (cnfTokens code).length = code.length / 2 := by
  simp only [cnfTokens, List.length_map, List.length_range]

/-- Random access to a complete token agrees with indexing the token list. -/
theorem cnfTokens_getElem? (code : List Bool) (i : ℕ) (hi : i < (cnfTokens code).length) :
    (cnfTokens code)[i]? = some (cnfTokenAt code i) := by
  rw [List.getElem?_eq_getElem hi]
  simp only [cnfTokens, List.getElem_map, List.getElem_range]

/-- Prefix token counting agrees with counting in the corresponding token list prefix. -/
theorem cnfPrefixCount_eq_countP (token : Bool × Bool) (code : List Bool) (k : ℕ)
    (hk : k ≤ (cnfTokens code).length) :
    cnfPrefixTokenCount token code k =
      ((cnfTokens code).take k).countP (fun a => decide (a = token)) := by
  rw [length_cnfTokens] at hk
  rw [cnfPrefixTokenCount, ← List.toFinset_range, List.nodup_range.card_eq_countP]
  simp only [cnfTokens, ← List.map_take, List.take_range, min_eq_left hk, List.countP_map,
    Function.comp_def]

private theorem cnfTokenAt_cons_pair (a b : Bool) (tail : List Bool) (i : ℕ) :
    cnfTokenAt (a :: b :: tail) (i + 1) = cnfTokenAt tail i := by
  have heven : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
  simp only [cnfTokenAt, heven, List.getElem?_cons_succ]

private theorem cnfTokens_cons_pair (a b : Bool) (tail : List Bool) :
    cnfTokens (a :: b :: tail) = (a, b) :: cnfTokens tail := by
  have hsize : (a :: b :: tail).length / 2 = tail.length / 2 + 1 := by
    simp only [List.length_cons]
    omega
  unfold cnfTokens
  rw [hsize, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  apply congrArg (List.cons (a, b))
  apply List.map_congr_left
  intro i _
  exact cnfTokenAt_cons_pair a b tail i

/-- Each doubled data bit becomes an equal token. -/
def cnfDataTokens (bits : List Bool) : List (Bool × Bool) := bits.map fun b => (b, b)

/-- A clause concatenates the doubled literal data and their terminators. -/
def cnfClauseTokens (clause : Clause) : List (Bool × Bool) :=
  clause.flatMap fun l => cnfDataTokens l.encodeRaw ++ [(false, true)]

/-- A formula concatenates its clauses followed by individual clause terminators. -/
def cnfFormulaTokens (formula : CNF) : List (Bool × Bool) :=
  formula.flatMap fun c => cnfClauseTokens c ++ [(true, false)]

private theorem cnfTokens_doubleBits (bits tail : List Bool) :
    cnfTokens (doubleBits bits ++ tail) = cnfDataTokens bits ++ cnfTokens tail := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp only [doubleBits_cons, List.cons_append, cnfTokens_cons_pair, cnfDataTokens,
        List.map_cons, ih]

/-- Tokenizing an encoded clause followed by a suffix reads the clause tokens first. -/
theorem cnfTokens_clause_append (clause : Clause) (tail : List Bool) :
    cnfTokens (clause.encode ++ tail) = cnfClauseTokens clause ++ cnfTokens tail := by
  induction clause with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.encode_cons, List.append_assoc, cnfTokens_doubleBits, List.cons_append,
        List.nil_append, cnfTokens_cons_pair, ih, cnfClauseTokens, List.flatMap_cons]

/-- Tokenizing a complete formula followed by a suffix reads its formula tokens first. -/
theorem cnfTokens_formula_append (formula : CNF) (tail : List Bool) :
    cnfTokens (formula.encode ++ tail) = cnfFormulaTokens formula ++ cnfTokens tail := by
  induction formula with
  | nil => rfl
  | cons c cs ih =>
      simp only [CNF.encode_cons, List.append_assoc, cnfTokens_clause_append, List.cons_append,
        List.nil_append, cnfTokens_cons_pair, ih, cnfFormulaTokens, List.flatMap_cons]

/-- The token list of the canonical encoded formula is its concatenated literal and clause data. -/
theorem cnfTokens_encode (formula : CNF) : cnfTokens formula.encode = cnfFormulaTokens formula := by
  simpa only [List.append_nil, show cnfTokens [] = [] from rfl] using
    cnfTokens_formula_append formula []

/-- The data bits contain neither of the two unequal pairs. -/
theorem cnfDataTokens_count_marker (bits : List Bool) (token : Bool × Bool)
    (h : token.1 ≠ token.2) :
    (cnfDataTokens bits).countP (fun a => decide (a = token)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro b hb
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hb
  intro hm
  have he := decide_eq_true_eq.mp hm
  exact h ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))

/-- Clause tokens contain one literal terminator per literal and no clause terminator. -/
theorem cnfClauseTokens_counts (clause : Clause) :
    (cnfClauseTokens clause).countP (fun a => decide (a = (false, true))) = clause.length ∧
    (cnfClauseTokens clause).countP (fun a => decide (a = (true, false))) = 0 := by
  induction clause with
  | nil => exact ⟨rfl, rfl⟩
  | cons l ls ih =>
      change ((cnfDataTokens l.encodeRaw ++ [(false, true)]) ++ cnfClauseTokens ls).countP
        (fun a => decide (a = (false, true))) = (l :: ls).length ∧
        ((cnfDataTokens l.encodeRaw ++ [(false, true)]) ++ cnfClauseTokens ls).countP
          (fun a => decide (a = (true, false))) = 0
      simp [cnfDataTokens_count_marker _ (false, true) (by decide),
        cnfDataTokens_count_marker _ (true, false) (by decide), ih.1, ih.2]

/-- The two separator counts of canonical formula tokens are its literal and clause totals. -/
theorem cnfFormulaTokens_counts (formula : CNF) :
    (cnfFormulaTokens formula).countP (fun a => decide (a = (false, true))) =
      formula.flatten.length ∧
    (cnfFormulaTokens formula).countP (fun a => decide (a = (true, false))) = formula.length := by
  induction formula with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
      change ((cnfClauseTokens c ++ [(true, false)]) ++ cnfFormulaTokens cs).countP
        (fun a => decide (a = (false, true))) = (c :: cs).flatten.length ∧
        ((cnfClauseTokens c ++ [(true, false)]) ++ cnfFormulaTokens cs).countP
          (fun a => decide (a = (true, false))) = (c :: cs).length
      simp [(cnfClauseTokens_counts c).1, (cnfClauseTokens_counts c).2, ih.1, ih.2]

/-- Counting the literal terminators in a canonical encoding gives the occurrence count. -/
theorem cnfLiteralCount_encode (formula : CNF) :
    cnfLiteralCount formula.encode = formula.flatten.length := by
  unfold cnfLiteralCount
  rw [cnfPrefixCount_eq_countP _ _ _ (length_cnfTokens _).ge,
    List.take_of_length_le (length_cnfTokens _).le, cnfTokens_encode]
  exact (cnfFormulaTokens_counts formula).1

/-- Counting clause terminators in a canonical encoding gives the formula's clause count. -/
theorem cnfClauseCount_encode (formula : CNF) :
    cnfClauseCount formula.encode = formula.length := by
  unfold cnfClauseCount
  rw [cnfPrefixCount_eq_countP _ _ _ (length_cnfTokens _).ge,
    List.take_of_length_le (length_cnfTokens _).le, cnfTokens_encode]
  exact (cnfFormulaTokens_counts formula).2

end Permanents
