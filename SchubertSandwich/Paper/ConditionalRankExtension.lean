import SchubertSandwich.Paper.PermutationCodes
import SchubertSandwich.RelativizedClasses.FiniteCountTable

/-! # Extending exact witness counts from sufficiently large ranks

There are finitely many valid encodings in bounded rank. A constant table
supplies their counts, and the general verifier is guarded by validity and
balance. Zero padding gives a common polynomial witness length.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses LinearProgramming Set SchubertIntersections
open scoped Classical

private def boundedRankEncoding (N : ℕ)
    (data : Σ n : Fin N, Fin 3 → Fin n.val → Fin (n.val + 1)) : List Bool :=
  permutationCode data.1.val (List.ofFn fun i => (data.2 0 i).val)
    (List.ofFn fun i => (data.2 1 i).val) (List.ofFn fun i => (data.2 2 i).val)

private def boundedListEntries {n : ℕ} (L : List ℕ) (hl : L.length = n)
    (hentry : ∀ a ∈ L, a ≤ n) (i : Fin n) : Fin (n + 1) :=
  ⟨L.get (i.cast hl.symm), Nat.lt_succ_of_le (hentry _ (List.get_mem _ _))⟩

private theorem ofFn_boundedListEntries {n : ℕ} (L : List ℕ) (hl : L.length = n)
    (hentry : ∀ a ∈ L, a ≤ n) :
    List.ofFn (fun i => (boundedListEntries L hl hentry i).val) = L := by
  subst n
  exact List.ofFn_get L

/-- For a fixed rank cutoff there are only finitely many valid external codes. -/
theorem validSchubertInputs_boundedRank_finite (N : ℕ) :
    {z | PaperTripleValid z ∧ paperRank z < N}.Finite := by
  apply (finite_range (boundedRankEncoding N)).subset
  intro code hcode
  obtain ⟨n, u, v, w, _, hu, hv, hw, hentries, hc, _⟩ := (paperTripleValid_iff code).mp hcode.1
  have hr : n < N := by
    have h := hcode.2
    change paperRank code < N at h
    rwa [hc, paperRank_permutationCode n u v w hu hv hw] at h
  have he₀ : ∀ a ∈ u, a ≤ n := fun a ha => (hentries a (by simp [ha])).2
  have he₁ : ∀ a ∈ v, a ≤ n := fun a ha => (hentries a (by simp [ha])).2
  have he₂ : ∀ a ∈ w, a ≤ n := fun a ha => (hentries a (by simp [ha])).2
  let b : Fin 3 → Fin n → Fin (n + 1) :=
    ![boundedListEntries u hu he₀, boundedListEntries v hv he₁, boundedListEntries w hw he₂]
  refine ⟨⟨⟨n, hr⟩, b⟩, ?_⟩
  change permutationCode n
      (List.ofFn fun i => (boundedListEntries u hu he₀ i).val)
      (List.ofFn fun i => (boundedListEntries v hv he₁ i).val)
      (List.ofFn fun i => (boundedListEntries w hw he₂ i).val) = code
  rw [ofFn_boundedListEntries, ofFn_boundedListEntries, ofFn_boundedListEntries]
  exact hc.symm

private theorem schubert_of_unbalanced {code : List Bool} (hvalid : PaperTripleValid code)
    (hbad : ¬ inputIsBalanced (paperTripleToInternal code)) : schubert code = 0 := by
  let hv := validPermutationTriple_translation hvalid
  rw [schubert_of_translated hv]
  exact schubertCoefficient_of_not_balanced _ _ _
    (fun h => hbad ((inputIsBalanced_iff _ hv).mpr h))

/-- A deterministic exact witness count on sufficiently large valid balanced
inputs extends to the full Schubert count by the fixed table and guards. -/
theorem schubert_mem_SharpP_of_large_balanced {N : ℕ} {f : List Bool → ℕ} (hf : f ∈ SharpP)
    (hlarge : ∀ code, PaperTripleValid code → inputIsBalanced (paperTripleToInternal code) →
      N ≤ paperRank code → f code = schubert code) : schubert ∈ SharpP := by
  obtain ⟨p, verifier, hverify, hc⟩ := hf
  let exceptions := (validSchubertInputs_boundedRank_finite (max N 2)).toFinset
  let guarded : Language := {code | PaperTripleValid (pairFst code) ∧
    inputIsBalanced (paperTripleToInternal (pairFst code)) ∧ code ∈ verifier}
  have hguard : guarded ∈ P := mem_P_of_fpPred
    ((paperTripleValid_fpPred.comp pairFst_mem_FP).and
      ((inputIsBalanced_fpPred.comp (mem_FP_comp pairFst_mem_FP paperTripleToInternal_mem_FP)).and
        (fpPred_of_mem_P hverify)))
  refine mem_SharpP_of_finite_count_table (polynomial_eval_unary p (UnaryFn.length id_mem_FP))
    hguard exceptions ?_
  intro code hcode
  by_cases hvalid : PaperTripleValid code
  · by_cases hbalanced : inputIsBalanced (paperTripleToInternal code)
    · have hN : N ≤ paperRank code := by
        by_contra hnot
        apply hcode
        exact (Set.Finite.mem_toFinset (validSchubertInputs_boundedRank_finite (max N 2))).mpr
          ⟨hvalid, (Nat.lt_of_not_ge hnot).trans_le (le_max_left _ _)⟩
      rw [← hlarge code hvalid hbalanced hN, hc]
      unfold witnessCount
      congr 1
      apply Finset.ext
      intro bits
      simp only [Finset.mem_filter, Finset.mem_univ, guarded, mem_ofPred_eq,
        pairFst_pair, hvalid, hbalanced, true_and]
    · rw [schubert_of_unbalanced hvalid hbalanced]
      simp [witnessCount, guarded, hbalanced]
  · rw [schubert_of_invalid hvalid]
    simp [witnessCount, guarded, hvalid]

end Sandwich
