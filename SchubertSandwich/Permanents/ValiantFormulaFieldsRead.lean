import SchubertSandwich.Permanents.ValiantFormulaFieldsTokens

/-! # Exact occurrence fields of a canonical SAT formula -/

namespace Permanents

open Complexity.SAT LinearProgramming

private theorem firstIdx_eq_of_first {p : ℕ → Prop} [DecidablePred p] {N i : ℕ}
    (hi : i < N) (hp : p i) (hearlier : ∀ j < i, ¬ p j) : firstIdx p N = i := by
  have hfound : firstIdx p N < N := firstIdx_lt_iff.mpr ⟨i, hi, hp⟩
  apply le_antisymm
  · by_contra! h
    exact not_of_lt_firstIdx h hp
  · by_contra! h
    exact hearlier _ h (firstIdx_spec hfound)

private theorem cnfPrefixCount_mono (token : Bool × Bool) (code : List Bool) :
    Monotone (cnfPrefixTokenCount token code) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨hk.1.trans_le hij, hk.2⟩

private theorem cnfPrefixCount_succ {token : Bool × Bool} {code : List Bool} {i : ℕ}
    (hi : cnfTokenAt code i = token) :
    cnfPrefixTokenCount token code (i + 1) = cnfPrefixTokenCount token code i + 1 := by
  unfold cnfPrefixTokenCount
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hi,
    Finset.card_insert_of_notMem (by simp)]

private theorem cnfPrefixCount_of_split (token : Bool × Bool) {code : List Bool}
    {lead suffix : List (Bool × Bool)} (h : cnfTokens code = lead ++ suffix) :
    cnfPrefixTokenCount token code lead.length =
      lead.countP (fun a => decide (a = token)) := by
  have hle : lead.length ≤ (cnfTokens code).length := by
    rw [h, List.length_append]
    exact Nat.le_add_right _ _
  rw [cnfPrefixCount_eq_countP token code _ hle, h, List.take_left]

private theorem cnfTokenAt_of_split {code : List Bool} {lead suffix : List (Bool × Bool)}
    {token : Bool × Bool} (h : cnfTokens code = lead ++ token :: suffix) :
    cnfTokenAt code lead.length = token := by
  have hi : lead.length < (cnfTokens code).length := by
    rw [h, List.length_append, List.length_cons]
    omega
  have hread := cnfTokens_getElem? code lead.length hi
  rw [h, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hread
  exact Option.some.inj hread.symm

/-- The clause marker records precisely the prefix through the selected clause. -/
theorem cnfClauseLiteralEnd_encode_prefix (before after : CNF) (clause : Clause) :
    cnfClauseLiteralEnd (before ++ clause :: after).encode before.length =
      before.flatten.length + clause.length := by
  let code := (before ++ clause :: after).encode
  let prefixTokens := cnfFormulaTokens before ++ cnfClauseTokens clause
  have hsplit : cnfTokens code =
      prefixTokens ++ (true, false) :: cnfFormulaTokens after := by
    simp [code, prefixTokens, cnfTokens_encode, cnfFormulaTokens, List.flatMap_append,
      List.append_assoc]
  have hstop : prefixTokens.length < code.length / 2 := by
    rw [← length_cnfTokens, hsplit]
    simp only [List.length_append, List.length_cons]
    omega
  have hcounts (t : Bool × Bool) :
      cnfPrefixTokenCount t code prefixTokens.length =
        (cnfFormulaTokens before).countP (fun k => decide (k = t)) +
          (cnfClauseTokens clause).countP (fun k => decide (k = t)) := by
    rw [cnfPrefixCount_of_split t hsplit]
    exact List.countP_append
  have hclauses : cnfPrefixTokenCount (true, false) code prefixTokens.length = before.length := by
    rw [hcounts, (cnfFormulaTokens_counts before).2, (cnfClauseTokens_counts clause).2,
      Nat.add_zero]
  have hmarker : cnfClauseMarker code before.length = prefixTokens.length := by
    unfold cnfClauseMarker
    apply firstIdx_eq_of_first hstop ⟨cnfTokenAt_of_split hsplit, hclauses⟩
    intro j hj ⟨hjt, hjc⟩
    have hmono := cnfPrefixCount_mono (true, false) code
      (show j + 1 ≤ prefixTokens.length by omega)
    rw [cnfPrefixCount_succ hjt, hjc, hclauses] at hmono
    omega
  change cnfPrefixTokenCount (false, true) code (cnfClauseMarker code before.length) = _
  rw [hmarker, hcounts, (cnfFormulaTokens_counts before).1, (cnfClauseTokens_counts clause).1]

private theorem cnfTokenAt_inside_data {code bits : List Bool} {lead suffix : List (Bool × Bool)}
    (h : cnfTokens code = lead ++ (cnfDataTokens bits ++ suffix))
    {i : ℕ} (hlo : lead.length ≤ i) (hhi : i < lead.length + bits.length) :
    ∃ b, cnfTokenAt code i = (b, b) := by
  have hlen : (cnfDataTokens bits).length = bits.length := List.length_map _
  have hi : i < (cnfTokens code).length := by
    rw [h, List.length_append, List.length_append, hlen]
    omega
  have hk : i - lead.length < bits.length := by omega
  have hread := cnfTokens_getElem? code i hi
  rw [h, List.getElem?_append_right hlo,
    List.getElem?_append_left (show i - lead.length < (cnfDataTokens bits).length by omega),
    cnfDataTokens, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at hread
  exact ⟨bits[i - lead.length], Option.some.inj hread.symm⟩

private theorem cnfPrefixes_end_with_marker (clauses : CNF) (literals : Clause) :
    let P := cnfFormulaTokens clauses ++ cnfClauseTokens literals
    P = [] ∨ ∃ lead token, P = lead ++ [token] ∧
      (token = (false, true) ∨ token = (true, false)) := by
  induction literals using List.reverseRecOn with
  | nil =>
      induction clauses using List.reverseRecOn with
      | nil => exact Or.inl rfl
      | append_singleton clauses c _ =>
          refine Or.inr ⟨cnfFormulaTokens clauses ++ cnfClauseTokens c, (true, false), ?_,
            Or.inr rfl⟩
          simp [cnfFormulaTokens, cnfClauseTokens, List.flatMap_append, List.append_assoc]
  | append_singleton lits l _ =>
      refine Or.inr ⟨cnfFormulaTokens clauses ++ cnfClauseTokens lits ++
        cnfDataTokens l.encodeRaw, (false, true), ?_, Or.inl rfl⟩
      simp [cnfClauseTokens, List.flatMap_append, List.append_assoc]

/-- The selected occurrence of an encoded literal gives its variable, sign and clause. -/
theorem cnfLiteralFields_encode_prefix
    (beforeClauses afterClauses : CNF) (beforeLits afterLits : Clause) (l : Lit) :
    let code := (beforeClauses ++ (beforeLits ++ l :: afterLits) :: afterClauses).encode
    let occurrence := beforeClauses.flatten.length + beforeLits.length
    cnfLiteralVariable code occurrence = l.var ∧
    cnfLiteralSign code occurrence = l.sign ∧
    cnfLiteralClause code occurrence = beforeClauses.length := by
  let code := (beforeClauses ++ (beforeLits ++ l :: afterLits) :: afterClauses).encode
  let occurrence := beforeClauses.flatten.length + beforeLits.length
  let P := cnfFormulaTokens beforeClauses ++ cnfClauseTokens beforeLits
  let D := cnfDataTokens l.encodeRaw
  let S := cnfClauseTokens afterLits ++ (true, false) :: cnfFormulaTokens afterClauses
  let stop := P.length + D.length
  have htoks : cnfTokens code = P ++ (D ++ (false, true) :: S) := by
    simp [code, P, D, S, cnfTokens_encode, cnfFormulaTokens, cnfClauseTokens,
      List.flatMap_append, List.append_assoc]
  have hsplit : cnfTokens code = (P ++ D) ++ (false, true) :: S := by
    rw [List.append_assoc]
    exact htoks
  have hlen : D.length = l.encodeRaw.length := List.length_map _
  have hstop : stop < code.length / 2 := by
    simp only [← length_cnfTokens, htoks, List.length_append, List.length_cons, stop]
    omega
  have htoken : cnfTokenAt code stop = (false, true) := by
    simpa only [stop, List.length_append] using cnfTokenAt_of_split hsplit
  have hcounts (a : Bool × Bool) :
      cnfPrefixTokenCount a code stop =
        (P ++ D).countP (fun token => decide (token = a)) := by
    simpa only [List.length_append, stop] using cnfPrefixCount_of_split a hsplit
  have hlit : cnfPrefixTokenCount (false, true) code stop = occurrence := by
    rw [hcounts]
    simp only [P, D, occurrence, List.countP_append, (cnfFormulaTokens_counts beforeClauses).1,
      (cnfClauseTokens_counts beforeLits).1,
      cnfDataTokens_count_marker _ (false, true) (by decide), add_zero]
  have hmarker : cnfLiteralMarker code occurrence = stop := by
    unfold cnfLiteralMarker
    apply firstIdx_eq_of_first hstop ⟨htoken, hlit⟩
    intro i hi ⟨ht, hc⟩
    have hmono := cnfPrefixCount_mono (false, true) code (show i + 1 ≤ stop by omega)
    rw [cnfPrefixCount_succ ht, hc, hlit] at hmono
    omega
  have hstart : cnfLiteralStart code occurrence = P.length := by
    dsimp only [cnfLiteralStart]
    rw [hmarker]
    have hfirst : P.length < stop + 1 := by dsimp only [stop]; omega
    apply firstIdx_eq_of_first hfirst
    · intro i hi hlo
      have hi' : i < P.length + l.encodeRaw.length := by dsimp only [stop] at hi; omega
      obtain ⟨b, hb⟩ := cnfTokenAt_inside_data htoks hlo hi'
      rw [hb]
      cases b <;> decide
    · intro j hj htest
      rcases cnfPrefixes_end_with_marker beforeClauses beforeLits with hempty | hm
      · change P = [] at hempty
        simp only [hempty, List.length_nil, Nat.not_lt_zero] at hj
      · obtain ⟨lead, token, hp, hmixed⟩ := hm
        change P = lead ++ [token] at hp
        have hup : lead.length + 1 = P.length := by
          rw [hp, List.length_append, List.length_singleton]
        have hprefix : cnfTokens code = lead ++ token :: (D ++ (false, true) :: S) := by
          simpa only [hp, List.append_assoc, List.singleton_append] using htoks
        have hlt : lead.length < stop := by dsimp only [stop]; omega
        exact htest lead.length hlt (by omega)
          (by rw [cnfTokenAt_of_split hprefix]; exact hmixed)
  have hsign : cnfTokenAt code P.length = (l.sign, l.sign) := by
    apply cnfTokenAt_of_split
    simpa only [D, cnfDataTokens, Lit.encodeRaw, List.map_cons, List.cons_append] using htoks
  change cnfLiteralVariable code occurrence = l.var ∧
    cnfLiteralSign code occurrence = l.sign ∧
      cnfLiteralClause code occurrence = beforeClauses.length
  refine ⟨?_, ?_, ?_⟩
  · rw [cnfLiteralVariable, hmarker, hstart]
    rw [Lit.encodeRaw_length] at hlen
    dsimp only [stop]
    omega
  · rw [cnfLiteralSign, hstart, hsign]
  · rw [cnfLiteralClause, hmarker, hcounts]
    simp only [P, D, List.countP_append, (cnfFormulaTokens_counts beforeClauses).2,
      (cnfClauseTokens_counts beforeLits).2,
      cnfDataTokens_count_marker _ (true, false) (by decide), add_zero]

end Permanents
