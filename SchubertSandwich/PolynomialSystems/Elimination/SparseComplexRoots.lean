import SchubertSandwich.PolynomialSystems.Elimination.SparsePositiveRoots
import Mathlib.Analysis.Complex.Basic

/-! # Sparse complex polynomials at positive real arguments -/

namespace PolynomialSystems

open Polynomial

private noncomputable def projectComplexCoefficients (p : ℂ[X]) (proj : ℂ →ₗ[ℝ] ℝ) : ℝ[X] :=
  ∑ n ∈ p.support, monomial n (proj (p.coeff n))

private theorem coeff_projectComplexCoefficients (p : ℂ[X]) (proj : ℂ →ₗ[ℝ] ℝ) (i : ℕ) :
    (projectComplexCoefficients p proj).coeff i = proj (p.coeff i) := by
  classical
  rw [projectComplexCoefficients, finsetSum_coeff]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [coeff_monomial, hj]
  · rw [notMem_support_iff.mp hi, map_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : i ≠ j := fun he => hi (he ▸ hj)
    simp [coeff_monomial, Ne.symm hne]

private theorem eval_projectComplexCoefficients (p : ℂ[X]) (proj : ℂ →ₗ[ℝ] ℝ) (x : ℝ) :
    (projectComplexCoefficients p proj).eval x = proj (p.eval (x : ℂ)) := by
  rw [projectComplexCoefficients, eval_finsetSum, Polynomial.eval_eq_sum, Polynomial.sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_monomial]
  have he : p.coeff i * ((x : ℂ) ^ i) = (x ^ i) • p.coeff i := by
    rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]
  rw [he, map_smul, smul_eq_mul, mul_comm]

/-- The sparse positive-root bound applies to complex coefficients as well, since a
nonzero real or imaginary part of the coefficient vector retains every real root. -/
theorem card_pos_roots_lt_complex_support (p : ℂ[X]) (hp : p ≠ 0) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 < x ∧ p.IsRoot (x : ℂ)) : S.card < p.support.card := by
  classical
  obtain ⟨i, hi⟩ := (support_nonempty.mpr hp)
  have hn : p.coeff i ≠ 0 := mem_support_iff.mp hi
  obtain ⟨proj, hproj⟩ : ∃ proj : ℂ →ₗ[ℝ] ℝ, proj (p.coeff i) ≠ 0 := by
    by_cases hr : (p.coeff i).re = 0
    · refine ⟨Complex.imLm, ?_⟩
      intro him
      exact hn (Complex.ext hr him)
    · exact ⟨Complex.reLm, hr⟩
  let q := projectComplexCoefficients p proj
  have hq : q ≠ 0 := by
    intro he
    apply hproj
    rw [← coeff_projectComplexCoefficients, show projectComplexCoefficients p proj = q from rfl,
      he, coeff_zero]
  have hsub : q.support ⊆ p.support := by
    intro j hj
    apply mem_support_iff.mpr
    intro he
    exact (mem_support_iff.mp hj) (by rw [show q = projectComplexCoefficients p proj from rfl,
      coeff_projectComplexCoefficients, he, map_zero])
  apply (card_positive_roots_lt_support q hq S ?_).trans_le (Finset.card_le_card hsub)
  intro x hx
  obtain ⟨hpos, hroot⟩ := hS x hx
  refine ⟨hpos, ?_⟩
  change (projectComplexCoefficients p proj).eval x = 0
  rw [eval_projectComplexCoefficients, show p.eval (x : ℂ) = 0 from hroot, map_zero]

end PolynomialSystems
