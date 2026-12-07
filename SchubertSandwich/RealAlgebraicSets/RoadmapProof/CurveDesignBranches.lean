import SchubertSandwich.PolynomialSystems.Roadmaps.BranchSignCells
import SchubertSandwich.PolynomialSystems.Roadmaps.BivariateDegrees
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SmoothRootBranch
import Mathlib.Analysis.Complex.Basic

/-! # Cut sets for root branches and rigidity of membership -/

namespace RealAlgebraicSets.RoadmapProof

open Set Polynomial PolynomialSystems UniqueFactorizationMonoid

/-- **Rigidity.** If `h` is continuous on a preconnected set and `X^m * R'` vanishes on
its graph, while the constant coefficient of `R'` has no zero there, then `h` vanishes everywhere or
nowhere on the set. -/
theorem eq_zero_or_ne_zero_of_eliminant {J : Set ℝ} (hJ : IsPreconnected J) {h : ℝ → ℝ}
    (hh : ContinuousOn h J) (R' : Polynomial (Polynomial ℝ)) (m : ℕ)
    (hroot : ∀ t ∈ J, ((X : Polynomial (Polynomial ℝ)) ^ m * R').evalEval t (h t) = 0)
    (hcoeff : ∀ t ∈ J, (R'.coeff 0).eval t ≠ 0) :
    (∀ t ∈ J, h t = 0) ∨ (∀ t ∈ J, h t ≠ 0) := by
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJ
  let f₁ : J → ℝ := fun t => h t
  let f₂ : J → ℝ := fun t => R'.evalEval t (h t)
  have hf₁ : Continuous f₁ := hh.domRestrict
  have hf₂ : Continuous f₂ :=
    (contDiff_bivariateEvaluation R').continuous.comp
      (continuous_subtype_val.prodMk hh.domRestrict)
  let S : Set J := f₁ ⁻¹' {0}
  have hSc : IsClosed S := isClosed_singleton.preimage hf₁
  have hcompl : Sᶜ = f₂ ⁻¹' {0} := by
    ext t
    simp only [S, mem_compl_iff, mem_preimage, mem_singleton_iff, f₁, f₂]
    have h0 := hroot t t.2
    rw [evalEval_mul, evalEval_pow, evalEval_X, mul_eq_zero] at h0
    constructor
    · intro hne
      exact h0.resolve_left (pow_ne_zero _ hne)
    · intro hz hzero
      apply hcoeff t t.2
      rw [hzero] at hz
      simpa [evalEval, ← coeff_zero_eq_eval_zero] using hz
  have hSo : IsOpen S := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_singleton.preimage hf₂
  rcases isClopen_iff.1 ⟨hSc, hSo⟩ with hS | hS
  · right
    intro t ht h0
    have : (⟨t, ht⟩ : J) ∈ S := h0
    rw [hS] at this
    exact this
  · left
    intro t ht
    have : (⟨t, ht⟩ : J) ∈ S := by rw [hS]; trivial
    exact this

/-- **Branch lemma.** Outside a bounded finite set of complex parameters, every root of a nonzero
bivariate polynomial is a simple root of exactly one of its irreducible factors. -/
theorem exists_simple_factor_root_cuts (E : Polynomial (Polynomial ℂ)) (hE : E ≠ 0) {D : ℕ}
    (hd : E.natDegree ≤ D ∧ (Bivariate.swap E).natDegree ≤ D) :
    let F := bivariateIrreducibleFactors E
    ∃ Bad : Set ℂ, Bad.Finite ∧
      Bad.ncard ≤ (D + D) * (1 + (D + D) + F.card) * (D + (D + D) * D) ∧
      (∀ t ∉ Bad, ∀ r ∈ F, r.leadingCoeff.eval t ≠ 0) ∧
      ∀ t ∉ Bad, ∀ u, E.evalEval t u = 0 →
        ∃ r ∈ F, r.evalEval t u = 0 ∧ (derivative r).evalEval t u ≠ 0 ∧
          ∀ r' ∈ F, r'.evalEval t u = 0 → r' = r := by
  classical
  intro F
  have hmemF : ∀ r ∈ F, Irreducible r ∧ r ∣ E := by
    intro r hr
    have hr' : r ∈ normalizedFactors E := Multiset.mem_toFinset.1 hr
    exact ⟨irreducible_of_normalized_factor r hr', dvd_of_mem_normalizedFactors hr'⟩
  let tests : F → Polynomial (Polynomial ℂ) := fun r => derivative r.val
  have hdt : ∀ r : F, (tests r).natDegree ≤ D ∧ (Bivariate.swap (tests r)).natDegree ≤ D := by
    intro r
    obtain ⟨-, hdvd⟩ := hmemF r.val r.2
    have hdeg : r.val.natDegree ≤ D := (natDegree_le_of_dvd hdvd hE).trans hd.1
    have hcoef := coeff_natDegree_le_of_dvd hdvd hE ((natDegree_bivariate_swap_le_iff E D).1 hd.2)
    refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hdeg), ?_⟩
    rw [natDegree_bivariate_swap_le_iff]
    intro i
    rw [coeff_derivative]
    exact (natDegree_mul_le (p := r.val.coeff (i + 1))).trans
      (by simpa using (hcoef (i + 1)))
  obtain ⟨Bad, hfin, hcard, huniq, hlead, htest⟩ := exists_branch_sign_cuts E hE tests hd hdt
  refine ⟨Bad, hfin, by simpa [Fintype.card_coe] using hcard, fun t ht r hr => hlead t ht ⟨r, hr⟩,
    ?_⟩
  intro t ht u hu
  obtain ⟨r, hr, hruniq⟩ := huniq t ht u hu
  refine ⟨r.val, r.2, hr, ?_, fun r' hr' h' => congrArg Subtype.val (hruniq ⟨r', hr'⟩ h')⟩
  obtain ⟨hirr, -⟩ := hmemF r.val r.2
  have hpos : 0 < r.val.natDegree := by
    by_contra h0
    have h0' : r.val.natDegree = 0 := by omega
    have hc := hlead t ht r
    rw [eq_C_of_natDegree_eq_zero h0'] at hr
    rw [leadingCoeff, h0'] at hc
    simp [evalEval_C] at hr
    exact hc hr
  have hder : derivative r.val ≠ 0 := by
    intro h0
    rw [Polynomial.derivative_eq_zero.mp h0] at hpos
    exact lt_irrefl _ hpos
  have hndvd : ¬r.val ∣ tests r := by
    intro hdvd
    exact absurd (natDegree_le_of_dvd hdvd hder)
      (not_le.2 (natDegree_derivative_lt (ne_of_gt hpos)))
  exact htest r r hndvd t ht u hr

end RealAlgebraicSets.RoadmapProof
