import SchubertSandwich.PolynomialSystems.Roadmaps.RationalBranchFactors
import SchubertSandwich.PolynomialSystems.Roadmaps.ResultantDegrees
import SchubertSandwich.PolynomialSystems.Roadmaps.BivariateDegrees

/-! # Quantitative exceptional sets for signs on algebraic branches -/

namespace PolynomialSystems

open Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K]

private theorem positive_bidegree_of_irreducible {p : Polynomial (Polynomial K)}
    (hp : Irreducible p) : 0 < p.natDegree + (Bivariate.swap p).natDegree := by
  by_contra! h
  have ho : p.natDegree = 0 := by omega
  have hi : (Bivariate.swap p).natDegree = 0 := by omega
  have hzero := (natDegree_bivariate_swap_le_iff p 0).mp (Nat.le_of_eq hi) 0
  have hinner : (p.coeff 0).natDegree = 0 := Nat.eq_zero_of_le_zero hzero
  have he : p = C (C ((p.coeff 0).coeff 0)) :=
    (eq_C_of_natDegree_eq_zero ho).trans (congrArg C (eq_C_of_natDegree_eq_zero hinner))
  have hc : (p.coeff 0).coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [he, h, map_zero, map_zero])
  exact hp.not_isUnit (he.symm ▸ ((isUnit_iff_ne_zero.mpr hc).map C).map C)

private theorem card_le_bidegree_prod (s : Multiset (Polynomial (Polynomial K)))
    (hs : ∀ p ∈ s, Irreducible p) :
    s.card ≤ s.prod.natDegree + (Bivariate.swap s.prod).natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s hrec =>
    have hs' (q : Polynomial (Polynomial K)) (hq : q ∈ s) : Irreducible q := hs q
      (Multiset.mem_cons_of_mem hq)
    have hp : Irreducible p := hs p (Multiset.mem_cons_self _ _)
    have hnonzero : s.prod ≠ 0 := by
      intro hz
      exact (hs' 0 (Multiset.prod_eq_zero_iff.mp hz)).ne_zero rfl
    have hsdeg := hrec hs'
    have hpdeg := positive_bidegree_of_irreducible hp
    rw [Multiset.card_cons, Multiset.prod_cons, map_mul, natDegree_mul hp.ne_zero hnonzero,
      natDegree_mul ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hp.ne_zero)
        ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hnonzero)]
    omega

/-- The distinct normalized irreducible factors of a bivariate polynomial. -/
noncomputable def bivariateIrreducibleFactors (p : Polynomial (Polynomial K)) :
    Finset (Polynomial (Polynomial K)) := by
  classical
  exact (normalizedFactors p).toFinset

/-- The number of distinct irreducible factors is bounded by the sum
of the two input degrees. -/
theorem card_normalizedFactors_le_bidegrees (p : Polynomial (Polynomial K)) (hp : p ≠ 0) :
    (bivariateIrreducibleFactors p).card ≤ p.natDegree + (Bivariate.swap p).natDegree := by
  classical
  let F := normalizedFactors p
  let s := (Bivariate.swap (R := K)).toRingHom
  have hd : F.prod ∣ p := (prod_normalizedFactors hp).dvd
  have h₁ : F.prod.natDegree ≤ p.natDegree := natDegree_le_of_dvd hd hp
  have hsn : s p ≠ 0 := (map_ne_zero_iff s Bivariate.swap.injective).mpr hp
  have h₂ : (s F.prod).natDegree ≤ (s p).natDegree := natDegree_le_of_dvd (s.map_dvd hd) hsn
  have hf (q : Polynomial (Polynomial K)) (hq : q ∈ F) : Irreducible q :=
    irreducible_of_normalized_factor q hq
  have hprod : F.card ≤ F.prod.natDegree + (s F.prod).natDegree := card_le_bidegree_prod F hf
  have hcard : F.toFinset.card ≤ F.card := Multiset.toFinset_card_le (m := F)
  change F.toFinset.card ≤ _
  exact hcard.trans (hprod.trans (Nat.add_le_add h₁ h₂))

/-- A test coprime to an irreducible branch can vanish there only
above the roots of a bounded resultant. -/
theorem nonzero_test_outside_branch_exception (p q : Polynomial (Polynomial K))
    (hp : Irreducible p) (hdegree : 0 < p.natDegree) (hd : ¬p ∣ q) :
    ∃ E : Polynomial K, E ≠ 0 ∧
      E.natDegree ≤ (p.natDegree + q.natDegree) *
        max (Bivariate.swap p).natDegree (Bivariate.swap q).natDegree ∧
      ∀ t u : K, E.eval t ≠ 0 → p.evalEval t u = 0 → q.evalEval t u ≠ 0 := by
  let r := p.resultant q
  let f := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hz := resultant_ne_zero (p.map f) (q.map f) (isCoprime_fraction_map_of_irreducible hp hd)
  rw [natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf, resultant_map_map] at hz
  have hr : r ≠ 0 := fun h => hz (by rw [show p.resultant q = r from rfl, h, map_zero])
  have hp' := (natDegree_bivariate_swap_le_iff p _).mp (le_max_left
    (Bivariate.swap p).natDegree (Bivariate.swap q).natDegree)
  have hq' := (natDegree_bivariate_swap_le_iff q _).mp (le_max_right
    (Bivariate.swap p).natDegree (Bivariate.swap q).natDegree)
  refine ⟨r, hr, natDegree_resultant_le p q _ _ hp' hq', fun t u ht hu hqu => ?_⟩
  let s := evalRingHom t
  have h := resultant_eq_zero_of_eval_eq_zero (p.map s) (q.map s) natDegree_map_le natDegree_map_le
    (Or.inl hdegree.ne') ((map_evalRingHom_eval _ _ _).trans hu)
      ((map_evalRingHom_eval _ _ _).trans hqu)
  rw [resultant_map_map] at h
  exact ht h

end PolynomialSystems
