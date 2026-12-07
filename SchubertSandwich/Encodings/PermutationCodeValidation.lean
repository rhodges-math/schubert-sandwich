import SchubertSandwich.Encodings.PermutationCodeCorrectness
import SchubertSandwich.Encodings.TokenReconstruction

/-!
# Exact validity of the external triple format

An accepted stream reconstructs as its positive rank and exactly three positive entry lists.
Conversely, a complete one-based code with permutation lists passes all of the parser's checks.
-/

noncomputable section

namespace Encodings

private theorem map_range_three {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range (3 * n)).map f = (List.range n).map f ++
      (List.range n).map (fun i => f (n + i)) ++
      (List.range n).map (fun i => f (2 * n + i)) := by
  rw [show 3 * n = (n + n) + n by omega, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, Function.comp_def]
  congr 2
  funext i
  congr 1
  omega

/-- Accepted external strings are exactly complete positive codes of three permutation lists. -/
theorem paperTripleValid_iff (code : List Bool) : PaperTripleValid code ↔
    ∃ (rank : ℕ) (first second third : List ℕ), 0 < rank ∧
      first.length = rank ∧ second.length = rank ∧ third.length = rank ∧
      (∀ value ∈ first ++ second ++ third, 0 < value ∧ value ≤ rank) ∧
      code = permutationCode rank first second third ∧
      ValidPermutationTriple (encodeTriple (first.map (fun value => value - 1))
        (second.map (fun value => value - 1)) (third.map (fun value => value - 1))) := by
  constructor
  · intro hvalid
    let rank := paperRank code
    let tail := positiveRemainder code
    let block := fun component : ℕ => (List.range rank).map
      (fun index => paperEntry code (component * rank + index))
    let first := block 0
    let second := block 1
    let third := block 2
    let entries := (List.range (3 * rank)).map (paperEntry code)
    have hshift (index : ℕ) : tokenTail tail index = tokenTail code (index + 1) := by
      simp only [tokenTail, Function.iterate_succ_apply, tail]
    have htokens : ∀ index < 3 * rank, PositiveToken (rank + 1) (tokenTail tail index) := by
      intro index hi
      rw [hshift]
      exact (hvalid.2.2.1 index hi).1
    have htail : tail = positiveListCode entries := by
      have h := tokenTail_reconstruct (rank + 1) tail (3 * rank) htokens
      simp only [hshift] at h
      rw [hvalid.2.2.2.1, List.append_nil] at h
      exact h
    have hentries : entries = first ++ second ++ third := by
      simpa only [entries, first, second, third, block, zero_mul, zero_add, one_mul] using
        map_range_three rank (paperEntry code)
    have hcode : code = permutationCode rank first second third := by
      have hheader := hvalid.1.2
      change code = positiveIntCode rank ++ tail at hheader
      calc
        code = positiveIntCode rank ++ tail := hheader
        _ = positiveIntCode rank ++ positiveListCode entries := congrArg _ htail
        _ = permutationCode rank first second third := by rw [hentries]; rfl
    have hblock (component : ℕ) (hc : component < 3) (value : ℕ)
        (hvalue : value ∈ block component) : 0 < value ∧ value ≤ rank := by
      obtain ⟨index, hi, rfl⟩ := List.mem_map.mp hvalue
      have hindex : index < rank := List.mem_range.mp hi
      have hcomponent : component * rank ≤ 2 * rank :=
        Nat.mul_le_mul_right rank (by omega)
      have hglobal : component * rank + index < 3 * rank := by omega
      have hentry := hvalid.2.2.1 (component * rank + index) hglobal
      exact ⟨hentry.1.1, hentry.2⟩
    have hbound : ∀ value ∈ first ++ second ++ third, 0 < value ∧ value ≤ rank := by
      intro value hvalue
      rcases List.mem_append.mp hvalue with hvalue | hvalue
      · rcases List.mem_append.mp hvalue with hvalue | hvalue
        · exact hblock 0 (by decide) value hvalue
        · exact hblock 1 (by decide) value hvalue
      · exact hblock 2 (by decide) value hvalue
    refine ⟨rank, first, second, third, paperRank_pos hvalid, ?_, ?_, ?_, hbound, hcode, ?_⟩
    · simp only [first, block, List.length_map, List.length_range]
    · simp only [second, block, List.length_map, List.length_range]
    · simp only [third, block, List.length_map, List.length_range]
    · have hcand : paperTripleCandidate code =
          encodeTriple (first.map (fun value => value - 1))
            (second.map (fun value => value - 1)) (third.map (fun value => value - 1)) := by
        simp only [paperTripleCandidate, paperList, first, second, third, block, rank,
          List.map_map, Function.comp_def]
      rw [← hcand]
      exact hvalid.2.2.2.2
  · rintro ⟨rank, first, second, third, hrank, hfirst, hsecond, hthird,
      hbound, rfl, hpermutations⟩
    exact paperTripleValid_permutationCode rank first second third hrank hfirst hsecond hthird
      hbound hpermutations

end Encodings
