
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.CoordinateResultant

/-! # Testing approximate pairs of projection roots -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem norm_ev_factors (q : ℂ[X]) {n : ℕ} (roots : Fin n → ℂ)
    (lead z : ℂ) (hfac : q = C lead * ∏ i, (X - C (roots i))) :
    ‖q.eval z‖ = ‖lead‖ * ∏ i, ‖z - roots i‖ := by
  rw [hfac]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, norm_mul, norm_prod]

/-- Two coordinate errors bound the norm error by their sum. -/
theorem norm_pair_approx_le {x y x' y' ε : ℝ}
    (hx : |x' - x| ≤ ε) (hy : |y' - y| ≤ ε) :
    ‖(⟨x', y'⟩ : ℂ) - ⟨x, y⟩‖ ≤ 2 * ε := by
  have h := (Complex.norm_le_abs_re_add_abs_im ((⟨x', y'⟩ : ℂ) - ⟨x, y⟩))
  change ‖(⟨x', y'⟩ : ℂ) - ⟨x, y⟩‖ ≤ |x' - x| + |y' - y| at h
  linarith

private theorem abs_sub_ge_of_approx {a b c δ ε : ℝ} (hac : δ ≤ |a - c|)
    (hba : |b - a| ≤ ε) : δ - ε ≤ |b - c| := by
  have ht := abs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel, abs_sub_comm a b] at ht
  linarith

private theorem norm_pair_sub_ge {x y x' y' δ ε : ℝ} (root : ℂ)
    (hx : |x' - x| ≤ ε) (hy : |y' - y| ≤ ε)
    (hgap : δ ≤ |x - root.re| ∨ δ ≤ |y - root.im|) :
    δ - ε ≤ ‖(⟨x', y'⟩ : ℂ) - root‖ := by
  rcases hgap with h | h
  · exact (abs_sub_ge_of_approx h hx).trans
      (Complex.abs_re_le_norm ((⟨x', y'⟩ : ℂ) - root))
  · exact (abs_sub_ge_of_approx h hy).trans
      (Complex.abs_im_le_norm ((⟨x', y'⟩ : ℂ) - root))

/-- Evaluating the original polynomial separates the recovered true pairs from
spurious pairs when both projection lists have sufficient resolution. -/
theorem approximateCoordinatePair_criterion (q : ℂ[X]) {n : ℕ} (roots : Fin n → ℂ)
    (lead : ℂ) (hfac : q = C lead * ∏ i, (X - C (roots i)))
    (hlead : 1 ≤ ‖lead‖) {B δ ε x y x' y' : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hsep : ε ≤ δ / 2) (hradius : ∀ i, ‖roots i‖ ≤ B)
    (hx : |x' - x| ≤ ε) (hy : |y' - y| ≤ ε)
    (hgapx : ∀ i, x ≠ (roots i).re → δ ≤ |x - (roots i).re|)
    (hgapy : ∀ i, y ≠ (roots i).im → δ ≤ |y - (roots i).im|)
    (hsmall : ‖lead‖ * (2 * ε * (2 * B + 2 * ε) ^ (n - 1)) < (δ / 2) ^ n) :
    ‖q.eval ⟨x', y'⟩‖ < (δ / 2) ^ n ↔ ∃ i, (⟨x, y⟩ : ℂ) = roots i := by
  classical
  let z : ℂ := ⟨x', y'⟩
  change ‖q.eval z‖ < _ ↔ _
  rw [norm_ev_factors q roots lead z hfac]
  constructor
  · intro h
    by_contra! hbad
    have hdist i : δ / 2 ≤ ‖z - roots i‖ := by
      have hgap : δ ≤ |x - (roots i).re| ∨ δ ≤ |y - (roots i).im| := by
        by_cases hre : x = (roots i).re
        · right
          apply hgapy i
          intro him
          exact hbad i (Complex.ext hre him)
        · exact Or.inl (hgapx i hre)
      exact (by linarith : δ / 2 ≤ δ - ε).trans (norm_pair_sub_ge (roots i) hx hy hgap)
    have hprod : (δ / 2) ^ n ≤ ∏ i, ‖z - roots i‖ := by
      have hprod₀ : (∏ _ : Fin n, δ / 2) ≤ ∏ i : Fin n, ‖z - roots i‖ :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hdist i)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod₀
    exact (not_lt_of_ge (hprod.trans
      (le_mul_of_one_le_left (by positivity) hlead))) h
  · rintro ⟨i, hi⟩
    have hnear : ‖z - roots i‖ ≤ 2 * ε := by
      rw [← hi]
      exact norm_pair_approx_le hx hy
    have hdist j : ‖z - roots j‖ ≤ 2 * B + 2 * ε := by
      have hsplit : z - roots j = (z - roots i) + (roots i - roots j) := by ring
      rw [hsplit]
      have htriangle := norm_add_le (z - roots i) (roots i - roots j)
      have hroots := norm_sub_le (roots i) (roots j)
      linarith [hradius i, hradius j]
    have hprod : (∏ j ∈ (univ : Finset (Fin n)).erase i, ‖z - roots j‖) ≤
        (2 * B + 2 * ε) ^ (n - 1) := by
      have h : (∏ j ∈ (univ : Finset (Fin n)).erase i, ‖z - roots j‖) ≤
          ∏ _ ∈ (univ : Finset (Fin n)).erase i, (2 * B + 2 * ε) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hdist j)
      rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hnear hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (by norm_num) hε)) (norm_nonneg _)).trans_lt hsmall

end PolynomialSystems
