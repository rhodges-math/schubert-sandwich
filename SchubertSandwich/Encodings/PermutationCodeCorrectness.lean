import SchubertSandwich.Encodings.PermutationCode

/-!
# Correctness of external permutation parsing

Token-prefix consumption recovers every one-based entry at its original position. Component
serialization then subtracts one from each entry without changing any of the three list lengths.
-/

noncomputable section

namespace Encodings

open Complexity

/-- An in-range entry of a complete bounded token stream is recovered exactly. -/
theorem paperEntry_permutationCode (rank : ℕ) (first second third : List ℕ)
    (hfirst : first.length = rank) (hsecond : second.length = rank)
    (hthird : third.length = rank)
    (hbound : ∀ value ∈ first ++ second ++ third, value ≤ rank)
    (index : ℕ) (hindex : index < (first ++ second ++ third).length) :
    paperEntry (permutationCode rank first second third) index =
      (first ++ second ++ third)[index] := by
  rw [paperEntry, paperRank_permutationCode rank first second third hfirst hsecond hthird,
    tokenTail_permutationCode rank first second third index (Nat.le_of_lt hindex),
    List.drop_eq_getElem_cons hindex]
  change positiveValueBound (rank + 1)
    (positiveIntCode ((first ++ second ++ third)[index]) ++ _) = _
  rw [positiveValueBound_code_append, min_eq_left]
  exact (hbound _ (List.getElem_mem hindex)).trans (Nat.le_succ rank)

private theorem paperList_block (code : List Bool) (rank component : ℕ)
    (selected : List ℕ) (hrank : paperRank code = rank) (hlength : selected.length = rank)
    (hentry : ∀ index < rank,
      paperEntry code (component * rank + index) = selected.getD index 0) :
    paperList code component = selected.map (fun value => value - 1) := by
  apply List.ext_getElem
  · simp only [paperList, List.length_map, List.length_range, hrank, hlength]
  · intro index hi _
    have hindex : index < rank := by
      simpa only [paperList, List.length_map, List.length_range, hrank] using hi
    have hvalue := hentry index hindex
    rw [List.getD_eq_getElem _ _ (by omega)] at hvalue
    simpa only [paperList, List.getElem_map, List.getElem_range, hrank] using
      congrArg (fun value : ℕ => value - 1) hvalue

/-- The candidate serializer translates all three complete one-based lists entry by entry. -/
theorem paperTripleCandidate_permutationCode (rank : ℕ) (first second third : List ℕ)
    (hfirst : first.length = rank) (hsecond : second.length = rank)
    (hthird : third.length = rank)
    (hbound : ∀ value ∈ first ++ second ++ third, value ≤ rank) :
    paperTripleCandidate (permutationCode rank first second third) =
      encodeTriple (first.map (fun value => value - 1))
        (second.map (fun value => value - 1)) (third.map (fun value => value - 1)) := by
  let code := permutationCode rank first second third
  have hrank : paperRank code = rank :=
    paperRank_permutationCode rank first second third hfirst hsecond hthird
  have h0 : paperList code 0 = first.map (fun value => value - 1) := by
    apply paperList_block code rank 0 first hrank hfirst
    intro index hi
    have hindex : index < (first ++ second ++ third).length := by
      simp only [List.length_append, hfirst, hsecond, hthird]
      omega
    have hentry := paperEntry_permutationCode rank first second third
      hfirst hsecond hthird hbound index hindex
    simp only [List.append_assoc] at hentry
    rw [List.getElem_append_left (by omega : index < first.length)] at hentry
    simp only [zero_mul, zero_add]
    exact hentry.trans (List.getD_eq_getElem (n := index) first 0 (by omega)).symm
  have h1 : paperList code 1 = second.map (fun value => value - 1) := by
    apply paperList_block code rank 1 second hrank hsecond
    intro index hi
    have hindex : rank + index < (first ++ second ++ third).length := by
      simp only [List.length_append, hfirst, hsecond, hthird]
      omega
    have hentry := paperEntry_permutationCode rank first second third
      hfirst hsecond hthird hbound (rank + index) hindex
    simp only [List.append_assoc] at hentry
    rw [List.getElem_append_right (by omega : first.length ≤ rank + index)] at hentry
    have hshift : rank + index - first.length = index := by omega
    simp only [hshift] at hentry
    rw [List.getElem_append_left (by omega : index < second.length)] at hentry
    simp only [one_mul]
    exact hentry.trans (List.getD_eq_getElem (n := index) second 0 (by omega)).symm
  have h2 : paperList code 2 = third.map (fun value => value - 1) := by
    apply paperList_block code rank 2 third hrank hthird
    intro index hi
    have hindex : 2 * rank + index < (first ++ second ++ third).length := by
      simp only [List.length_append, hfirst, hsecond, hthird]
      omega
    have hentry := paperEntry_permutationCode rank first second third
      hfirst hsecond hthird hbound (2 * rank + index) hindex
    simp only [List.append_assoc] at hentry
    rw [List.getElem_append_right (by omega : first.length ≤ 2 * rank + index)] at hentry
    have hshift : 2 * rank + index - first.length = rank + index := by omega
    simp only [hshift] at hentry
    rw [List.getElem_append_right (by omega : second.length ≤ rank + index)] at hentry
    have hshift' : rank + index - second.length = index := by omega
    simp only [hshift'] at hentry
    exact hentry.trans (List.getD_eq_getElem (n := index) third 0 (by omega)).symm
  change encodeTriple (paperList code 0) (paperList code 1) (paperList code 2) = _
  rw [h0, h1, h2]

/-- Positive complete streams whose zero-based lists are permutations pass every external test. -/
theorem paperTripleValid_permutationCode (rank : ℕ) (first second third : List ℕ)
    (hrank : 0 < rank) (hfirst : first.length = rank) (hsecond : second.length = rank)
    (hthird : third.length = rank)
    (hbound : ∀ value ∈ first ++ second ++ third, 0 < value ∧ value ≤ rank)
    (hpermutations : ValidPermutationTriple
      (encodeTriple (first.map (fun value => value - 1))
        (second.map (fun value => value - 1)) (third.map (fun value => value - 1)))) :
    PaperTripleValid (permutationCode rank first second third) := by
  have hsize := rank_le_length_permutationCode rank first second third hfirst hsecond hthird
  have hparsed := paperRank_permutationCode rank first second third hfirst hsecond hthird
  have hlength : (first ++ second ++ third).length = 3 * rank := by
    simp only [List.length_append, hfirst, hsecond, hthird]
    omega
  unfold PaperTripleValid
  rw [hparsed]
  refine ⟨positiveToken_code_append hrank (Nat.le_succ_of_le hsize) _, hsize, ?_, ?_, ?_⟩
  · intro index hi
    have hindex : index < (first ++ second ++ third).length := by omega
    have hvalue := hbound _ (List.getElem_mem hindex)
    constructor
    · rw [tokenTail_permutationCode rank first second third index (Nat.le_of_lt hindex),
        List.drop_eq_getElem_cons hindex]
      exact positiveToken_code_append hvalue.1 (hvalue.2.trans (Nat.le_succ rank)) _
    · rw [paperEntry_permutationCode rank first second third hfirst hsecond hthird
        (fun value hv => (hbound value hv).2) index hindex]
      exact hvalue.2
  · rw [tokenTail_permutationCode rank first second third (3 * rank) (by omega),
      ← hlength, List.drop_length]
    rfl
  · rw [paperTripleCandidate_permutationCode rank first second third hfirst hsecond hthird
      (fun value hv => (hbound value hv).2)]
    exact hpermutations

/-- The exact one-based code of three finite permutations translates to their old binary code. -/
theorem paperTripleToInternal_permutationCode {n : ℕ} (hn : 0 < n)
    (permutations : Fin 3 → Equiv.Perm (Fin n)) :
    paperTripleToInternal
      (permutationCode n (List.ofFn (fun i => (permutations 0 i).val + 1))
        (List.ofFn (fun i => (permutations 1 i).val + 1))
        (List.ofFn (fun i => (permutations 2 i).val + 1))) =
      encodeTriple (List.ofFn (fun i => (permutations 0 i).val))
        (List.ofFn (fun i => (permutations 1 i).val))
        (List.ofFn (fun i => (permutations 2 i).val)) := by
  let first := List.ofFn (fun i => (permutations 0 i).val + 1)
  let second := List.ofFn (fun i => (permutations 1 i).val + 1)
  let third := List.ofFn (fun i => (permutations 2 i).val + 1)
  have hfirst : first.length = n := by simp only [first, List.length_ofFn]
  have hsecond : second.length = n := by simp only [second, List.length_ofFn]
  have hthird : third.length = n := by simp only [third, List.length_ofFn]
  have hbound : ∀ value ∈ first ++ second ++ third, 0 < value ∧ value ≤ n := by
    intro value hvalue
    simp only [first, second, third, List.mem_append, List.mem_ofFn] at hvalue
    rcases hvalue with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (permutations 0 i).isLt⟩
    · exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (permutations 1 i).isLt⟩
    · exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt (permutations 2 i).isLt⟩
  have hpermutations : ValidPermutationTriple
      (encodeTriple (first.map (fun value => value - 1))
        (second.map (fun value => value - 1)) (third.map (fun value => value - 1))) := by
    simpa only [first, second, third, List.map_ofFn, Function.comp_def,
      Nat.add_sub_cancel] using
      validPermutationTriple_encodeTriple_ofFn permutations
  have hvalid := paperTripleValid_permutationCode n first second third hn
    hfirst hsecond hthird hbound hpermutations
  rw [paperTripleToInternal_of_valid hvalid,
    paperTripleCandidate_permutationCode n first second third hfirst hsecond hthird
      (fun value hv => (hbound value hv).2)]
  simp only [first, second, third, List.map_ofFn, Function.comp_def, Nat.add_sub_cancel]

end Encodings
