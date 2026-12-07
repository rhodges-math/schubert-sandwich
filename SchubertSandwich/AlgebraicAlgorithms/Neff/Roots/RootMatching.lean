
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootResultant
import Mathlib.Data.Fintype.EquivFin

/-! # Matching the roots after a small coefficient perturbation -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem norm_eval_sub_of_coeff_le (p q : ℂ[X]) (n : ℕ) {R E : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hR : 1 ≤ R) (hE : 0 ≤ E) (hcoeff : ∀ i ≤ n, ‖p.coeff i - q.coeff i‖ ≤ E)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖p.eval z - q.eval z‖ ≤ (n + 1 : ℕ) * (E * R ^ n) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), eval_eq_sum_range' (Nat.lt_succ_of_le hq),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (n + 1), (E * R ^ n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← sub_mul, norm_mul, norm_pow]
      have hpow : ‖z‖ ^ i ≤ R ^ n :=
        (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hR hle)
      exact mul_le_mul (hcoeff i hle) hpow (pow_nonneg (norm_nonneg _) i) hE
    _ = _ := by simp

private theorem matching_of_close {n : ℕ} (first second : Fin n → ℂ) {radius : ℝ}
    (hseparated : ∀ i j, i ≠ j → 2 * radius ≤ ‖first i - first j‖)
    (hclose : ∀ i, ∃ j, ‖first i - second j‖ < radius) :
    ∃ matchRoots : Fin n ≃ Fin n, ∀ i, ‖first i - second (matchRoots i)‖ < radius := by
  classical
  choose f hf using hclose
  have hf_inj : Function.Injective f := by
    intro i j h
    by_contra! hij
    have ht := norm_add_le (first i - second (f i)) (second (f j) - first j)
    rw [← h, sub_add_sub_cancel, norm_sub_rev (second (f i))] at ht
    have hj := hf j
    rw [← h] at hj
    linarith [hseparated i j hij, hf i, hj]
  refine ⟨Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩, ?_⟩
  exact hf

/-- For a separated family of roots, a uniform coefficient error gives a matching
with the equally long indexed family of a monic target polynomial. -/
theorem match_roots_of_small_coefficient_change (p q : ℂ[X]) (n : ℕ)
    (first second : Fin n → ℂ) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (hfirst : ∀ i, p.IsRoot (first i)) (hsecond : q = ∏ i, (X - C (second i)))
    {radius R E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E) (hpos : 0 < radius)
    (hbound : ∀ i, ‖first i‖ ≤ R)
    (hcoeff : ∀ j ≤ n, ‖p.coeff j - q.coeff j‖ ≤ E)
    (hsmall : (n + 1 : ℕ) * (E * R ^ n) < radius ^ n)
    (hseparated : ∀ i j, i ≠ j → 2 * radius ≤ ‖first i - first j‖) :
    ∃ matchRoots : Fin n ≃ Fin n, ∀ i, ‖first i - second (matchRoots i)‖ < radius := by
  apply matching_of_close first second hseparated
  intro i
  have hnorm := norm_eval_sub_of_coeff_le p q n hp hq hR hE hcoeff (first i) (hbound i)
  have hf : p.eval (first i) = 0 := hfirst i
  rw [hf, zero_sub, norm_neg] at hnorm
  have hvalue : ‖q.eval (first i)‖ < radius ^ n := hnorm.trans_lt hsmall
  rw [hsecond] at hvalue
  simp only [eval_prod, eval_sub, eval_X, eval_C, norm_prod] at hvalue
  by_contra! h
  have hprod : (∏ _ : Fin n, radius) ≤ ∏ j : Fin n, ‖first i - second j‖ :=
    Finset.prod_le_prod₀ (fun _ _ => hpos.le) (fun j _ => h j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact hvalue.not_ge hprod

end PolynomialSystems
