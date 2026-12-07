import SchubertSandwich.RealAlgebraicSets.WeakInequalities
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Compact algebraic lifts by square slack and positive rescaling -/

noncomputable section

namespace RealAlgebraicSets

open MvPolynomial Set PolynomialSystems
open scoped Classical

variable {σ ι κ ρ : Type*}

/-- Simultaneous positive diagonal rescaling acts on the coefficient of each monomial. -/
def scaleVariables (s : σ → ℝ) (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ a ∈ p.support, monomial a (p.coeff a * ∏ i ∈ a.support, s i ^ a i)

/-- Evaluation after diagonal rescaling is evaluation at the scaled coordinates. -/
theorem aeval_scaleVariables (s x : σ → ℝ) (p : MvPolynomial σ ℝ) :
    aeval x (scaleVariables s p) = aeval (fun i => s i * x i) p := by
  simp only [aeval_eq_eval, scaleVariables, map_sum, eval_monomial, Finsupp.prod]
  rw [eval_eq (fun i => s i * x i) p]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [mul_pow, Finset.prod_mul_distrib, mul_assoc]

/-- Diagonal scaling cannot increase a polynomial's total degree. -/
theorem scaleVariables_degree_le (s : σ → ℝ) (p : MvPolynomial σ ℝ) :
    (scaleVariables s p).totalDegree ≤ p.totalDegree := by
  unfold scaleVariables
  refine totalDegree_finsetSum_le fun a ha => ?_
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree ha)

private theorem squareSlack_point {p : ι → MvPolynomial σ ℝ} {q : κ → MvPolynomial σ ℝ}
    {z : (σ ⊕ κ) → ℝ} (hz : z ∈ zeroSet (squareSlack p q)) :
    z ∘ Sum.inl ∈ weakZeroSet p q := by
  rw [weakZeroSet_eq_image]
  exact ⟨z, hz, rfl⟩

private theorem squareSlack_coordBound [Fintype σ]
    (p : ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ)
    {K : Set (σ → ℝ)} (hK : IsCompact K) (hsub : weakZeroSet p q ⊆ K) :
    ∀ i : σ ⊕ κ, ∃ R ≥ (1 : ℝ), ∀ z ∈ zeroSet (squareSlack p q), |z i| ≤ R := by
  intro i
  cases i with
  | inl i =>
    obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn (continuous_apply i).continuousOn
    refine ⟨max 1 M, le_max_left _ _, fun z hz => ?_⟩
    have h := hm (z ∘ Sum.inl) (hsub (squareSlack_point hz))
    exact (by simpa only [Function.comp_apply, Real.norm_eq_abs] using h :
      |z (.inl i)| ≤ M).trans (le_max_right _ _)
  | inr i =>
    have hcont : Continuous (fun x : σ → ℝ => aeval x (q i)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (aeval_hasStrictFDerivAt (q i) x).hasFDerivAt.continuousAt
    obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max 1 (Real.sqrt M), le_max_left _ _, fun z hz => ?_⟩
    have hsq := hz (Sum.inr i)
    rw [squareSlack, map_sub, aeval_rename, map_pow, aeval_X, sub_eq_zero] at hsq
    have hval := hm (z ∘ Sum.inl) (hsub (squareSlack_point hz))
    rw [hsq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hval
    exact ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hval)).trans
      (le_max_right _ _)

end RealAlgebraicSets
