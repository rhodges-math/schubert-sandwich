import SchubertSandwich.PolynomialSystems.Roadmaps.BivariateSignTests
import Mathlib.Data.Set.Card.Arithmetic

/-! # Quantitative cuts for branch and sign selection -/

namespace PolynomialSystems

open Set Polynomial Finset UniqueFactorizationMonoid

variable {K I : Type*} [Field K] [Fintype I]

private theorem polynomial_root_count_le {p : Polynomial K} (hp : p ≠ 0) :
    {x | p.IsRoot x}.ncard ≤ p.natDegree := by
  classical
  have h : {x | p.IsRoot x} = (p.roots.toFinset : Set K) :=
    Set.ext fun _ => (mem_roots hp).symm.trans Multiset.mem_toFinset.symm
  rw [h, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le (m := p.roots)).trans (card_roots' p)

/-- A bounded set of parameter cuts keeps all nonvertical factors
separate and removes every zero of a test that is not identically
zero on a factor. -/
theorem exists_branch_sign_cuts (p : Polynomial (Polynomial K)) (hp : p ≠ 0)
    (tests : I → Polynomial (Polynomial K)) {D : ℕ}
    (hdp : p.natDegree ≤ D ∧ (Bivariate.swap p).natDegree ≤ D)
    (hdt : ∀ i, (tests i).natDegree ≤ D ∧ (Bivariate.swap (tests i)).natDegree ≤ D) :
    let F := bivariateIrreducibleFactors p
    ∃ Bad : Set K, Bad.Finite ∧
      Bad.ncard ≤ (D + D) * (1 + (D + D) + Fintype.card I) * (D + (D + D) * D) ∧
      (∀ t ∉ Bad, ∀ u, p.evalEval t u = 0 → ∃! r : F, r.val.evalEval t u = 0) ∧
      (∀ t ∉ Bad, ∀ r : F, r.val.leadingCoeff.eval t ≠ 0) ∧
      ∀ r : F, ∀ i, ¬r.val ∣ tests i →
        ∀ t ∉ Bad, ∀ u, r.val.evalEval t u = 0 → (tests i).evalEval t u ≠ 0 := by
  classical
  let F := bivariateIrreducibleFactors p
  let L := F ⊕ I
  let tests' (i : L) : Polynomial (Polynomial K) := Sum.elim Subtype.val tests i
  let R := F ⊕ (F × L)
  have hrMem (r : F) : r.val ∈ normalizedFactors p := Multiset.mem_toFinset.mp r.property
  have hirr (r : F) : Irreducible r.val := irreducible_of_normalized_factor _ (hrMem r)
  have hdeg (r : F) : r.val.natDegree ≤ D ∧ (Bivariate.swap r.val).natDegree ≤ D := by
    have hdiv := dvd_of_mem_normalizedFactors (hrMem r)
    exact ⟨(natDegree_le_of_dvd hdiv hp).trans hdp.1,
      (natDegree_bivariate_swap_le_iff _ D).mpr (coeff_natDegree_le_of_dvd hdiv hp
        ((natDegree_bivariate_swap_le_iff _ D).mp hdp.2))⟩
  have htestDeg (i : L) : (tests' i).natDegree ≤ D ∧ (Bivariate.swap (tests' i)).natDegree ≤ D :=
    Sum.rec hdeg hdt i
  have htest (r : F) (i : L) :
      ∃ E : Polynomial K, E ≠ 0 ∧ E.natDegree ≤ (D + D) * D ∧
        (0 < r.val.natDegree → ¬r.val ∣ tests' i →
          ∀ t u, E.eval t ≠ 0 → r.val.evalEval t u = 0 → (tests' i).evalEval t u ≠ 0) := by
    by_cases hm : 0 < r.val.natDegree
    · by_cases hd : r.val ∣ tests' i
      · exact ⟨1, one_ne_zero, by simp, fun _ h => (h hd).elim⟩
      · obtain ⟨E, hE, hD, hroot⟩ := nonzero_test_outside_branch_exception r.val (tests' i)
          (hirr r) hm hd
        exact ⟨E, hE, hD.trans (Nat.mul_le_mul (Nat.add_le_add (hdeg r).1 (htestDeg i).1)
          (max_le (hdeg r).2 (htestDeg i).2)), fun _ _ => hroot⟩
    · exact ⟨1, one_ne_zero, by simp, fun h => (hm h).elim⟩
  choose exc hne hbound hsafe using htest
  let Q : R → Polynomial K :=
    Sum.elim (fun r => r.val.leadingCoeff) (fun e => exc e.1 e.2)
  have hQ (j : R) : Q j ≠ 0 ∧ (Q j).natDegree ≤ D + (D + D) * D := by
    cases j with
    | inl r =>
      refine ⟨leadingCoeff_ne_zero.mpr (hirr r).ne_zero, ?_⟩
      exact ((natDegree_bivariate_swap_le_iff _ D).mp (hdeg r).2 r.val.natDegree).trans
        (by omega)
    | inr pair =>
      exact ⟨hne pair.1 pair.2, (hbound pair.1 pair.2).trans (by omega)⟩
  let Bad := ⋃ j : R, {t | (Q j).IsRoot t}
  have hBad : Bad.Finite := Set.finite_iUnion (fun j => finite_setOfPred_isRoot (hQ j).1)
  have hcount : Bad.ncard ≤ Fintype.card R * (D + (D + D) * D) := by
    have hU := Finset.set_ncard_biUnion_le (univ : Finset R) (fun j => {t | (Q j).IsRoot t})
    simp only [Finset.mem_univ, Set.iUnion_true] at hU
    refine hU.trans ?_
    calc
      _ ≤ ∑ _j : R, (D + (D + D) * D) := Finset.sum_le_sum fun j _ =>
        (polynomial_root_count_le (hQ j).1).trans (hQ j).2
      _ = _ := by simp
  have hRcard : Fintype.card R ≤ (D + D) * (1 + (D + D) + Fintype.card I) := by
    have hf : F.card ≤ D + D := (card_normalizedFactors_le_bidegrees p hp).trans
      (Nat.add_le_add hdp.1 hdp.2)
    simp only [R, L, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]
    calc
      _ = F.card * (1 + F.card + Fintype.card I) := by ring
      _ ≤ _ := Nat.mul_le_mul hf (by omega)
  have hlead (t : K) (ht : t ∉ Bad) (r : F) : r.val.leadingCoeff.eval t ≠ 0 :=
    fun hz => ht (mem_iUnion.mpr ⟨Sum.inl r, hz⟩)
  have hpositive (t : K) (ht : t ∉ Bad) (u : K) (r : F) (hr : r.val.evalEval t u = 0) :
      0 < r.val.natDegree := by
    by_contra! h
    have hz : r.val.natDegree = 0 := Nat.eq_zero_of_le_zero h
    have hc : r.val.coeff 0 = r.val.leadingCoeff := by rw [← hz, coeff_natDegree]
    rw [eq_C_of_natDegree_eq_zero hz, evalEval_C, hc] at hr
    exact hlead t ht r hr
  have hs (t : K) (ht : t ∉ Bad) (r : F) (i : L) (hdvd : ¬r.val ∣ tests' i)
      (u : K) (hr : r.val.evalEval t u = 0) : (tests' i).evalEval t u ≠ 0 :=
    hsafe r i (hpositive t ht u r hr) hdvd t u (fun hz => ht (mem_iUnion.mpr ⟨Sum.inr (r, i),
      hz⟩)) hr
  refine ⟨Bad, hBad, hcount.trans (Nat.mul_le_mul_right _ hRcard), ?_, hlead, ?_⟩
  · intro t ht u hu
    have h := evalEval_dvd t u (prod_normalizedFactors hp).dvd'
    rw [hu, zero_dvd_iff, evalEval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨r, hr, hval⟩ := h
    let sr : F := ⟨r, Multiset.mem_toFinset.mpr hr⟩
    refine ⟨sr, hval, fun s hz => ?_⟩
    by_contra hh
    have hdvd : ¬r ∣ s.val := fun hd => hh (Subtype.val_injective
      (normalizedFactors_eq_of_dvd p r hr s.val (hrMem s) hd).symm)
    exact (hs t ht sr (Sum.inl s) hdvd u hval) hz
  · intro r i h t ht u hr
    exact hs t ht r (Sum.inr i) h u hr

end PolynomialSystems
