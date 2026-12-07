
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourNewton

/-! # Quantitative stability of Newton's triangular coefficient equations -/

namespace PolynomialSystems

open Finset Polynomial
open scoped Polynomial BigOperators

private theorem card_lowerNewtonPairs_le (n : ℕ) : (lowerNewtonPairs n).card ≤ n := by
  classical
  have hmem : (n, 0) ∈ Finset.antidiagonal n := by simp
  have hsub : lowerNewtonPairs n ⊆ (Finset.antidiagonal n).erase (n, 0) := by
    intro p hp
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨fun h => by simp [h] at hlt, hmem⟩
  calc
    _ ≤ ((Finset.antidiagonal n).erase (n, 0)).card := Finset.card_le_card hsub
    _ = n := by rw [Finset.card_erase_of_mem hmem, Nat.card_antidiagonal, Nat.add_sub_cancel]

private theorem norm_newtonSum_le (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (terms : {p // p ∈ lowerNewtonPairs (n + 1)} → ℂ)
    (hterms : ∀ p, ‖terms p‖ ≤ B) :
    ‖((-1 : ℂ) ^ (n + 2) * ∑ p ∈ (lowerNewtonPairs (n + 1)).attach, terms p) /
      ((n : ℂ) + 1)‖ ≤ B := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← Nat.cast_succ,
    Complex.norm_natCast]
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ ∑ p ∈ (lowerNewtonPairs (n + 1)).attach, ‖terms p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ (lowerNewtonPairs (n + 1)).attach, B := Finset.sum_le_sum (fun p _ => hterms p)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
      have hcard : ((lowerNewtonPairs (n + 1)).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast card_lowerNewtonPairs_le (n + 1)
      linarith [mul_le_mul_of_nonneg_right hcard hB]

private theorem lowerNewtonPairs_indices {n : ℕ} (p : {p // p ∈ lowerNewtonPairs n}) :
    p.val.1 < n ∧ 0 < p.val.2 ∧ p.val.2 ≤ n := by
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp p.property
  have h := Finset.mem_antidiagonal.mp hmem
  omega

/-- Bounded moments give an exponential envelope for the Newton coefficients. -/
theorem norm_newtonElementary_le (moments : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (n : ℕ) (hbound : ∀ j, 0 < j → j ≤ n → ‖moments j‖ ≤ B) :
    ‖newtonElementary moments n‖ ≤ (B + 1) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [newtonElementary]
    | succ n =>
      rw [newtonElementary]
      apply norm_newtonSum_le n (by positivity)
      intro p
      obtain ⟨hlt, hp, hpn⟩ := lowerNewtonPairs_indices p
      have hi := ih _ hlt (fun j hj hjn => hbound j hj (hjn.trans hlt.le))
      have hm := hbound _ hp hpn
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc
        _ ≤ (B + 1) ^ p.val.1 * B := mul_le_mul hi hm (norm_nonneg _) (by positivity)
        _ ≤ (B + 1) ^ n * (B + 1) :=
          mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith) hB (by positivity)
        _ = _ := (pow_succ _ _).symm

/-- Uniform precision of the first n moments controls the error in the nth
coefficient. Both inputs may have any complex moments in the specified envelope. -/
theorem norm_newtonElementary_sub_le (first second : ℕ → ℂ) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (n : ℕ)
    (hfirst : ∀ j, 0 < j → j ≤ n → ‖first j‖ ≤ B)
    (hsecond : ∀ j, 0 < j → j ≤ n → ‖second j‖ ≤ B)
    (hdist : ∀ j, 0 < j → j ≤ n → ‖first j - second j‖ ≤ ε) :
    ‖newtonElementary first n - newtonElementary second n‖ ≤ (n : ℝ) * (B + 1) ^ n * ε := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [newtonElementary]
    | succ n =>
      rw [newtonElementary, newtonElementary, ← sub_div, ← mul_sub, ← Finset.sum_sub_distrib,
        Nat.cast_succ]
      apply norm_newtonSum_le n (by positivity)
      intro p
      obtain ⟨hlt, hp, hpn⟩ := lowerNewtonPairs_indices p
      let i := p.val.1
      let j := p.val.2
      have hi := ih i hlt (fun j hj hjn => hfirst j hj (hjn.trans hlt.le))
        (fun j hj hjn => hsecond j hj (hjn.trans hlt.le))
        (fun j hj hjn => hdist j hj (hjn.trans hlt.le))
      have hs := norm_newtonElementary_le second hB i
        (fun j hj hjn => hsecond j hj (hjn.trans hlt.le))
      let a := newtonElementary first i
      let b := newtonElementary second i
      let c := first j
      let d := second j
      change ‖(-1 : ℂ) ^ i * a * c - (-1 : ℂ) ^ i * b * d‖ ≤ _
      have he : (-1 : ℂ) ^ i * a * c - (-1 : ℂ) ^ i * b * d =
          (-1 : ℂ) ^ i * ((a - b) * c + b * (c - d)) := by ring
      rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hcoe : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i ≤ n by omega)
      have hf := hfirst _ hp hpn
      have hd := hdist _ hp hpn
      calc
        _ ≤ ((i : ℝ) * (B + 1) ^ i * ε) * B + (B + 1) ^ i * ε :=
          add_le_add (mul_le_mul hi hf (norm_nonneg _) (by positivity))
            (mul_le_mul hs hd (norm_nonneg _) (by positivity))
        _ ≤ ((i : ℝ) + 1) * (B + 1) ^ (i + 1) * ε := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hε)
            (pow_nonneg (by positivity : 0 ≤ B + 1) i),
            mul_nonneg (mul_nonneg hB hε) (pow_nonneg (by positivity : 0 ≤ B + 1) i)]
        _ ≤ (↑(n + 1 : ℕ) : ℝ) * (B + 1) ^ (n + 1) * ε := by
          apply mul_le_mul_of_nonneg_right _ hε
          have hstep : i + 1 ≤ n + 1 := by omega
          apply mul_le_mul _ (pow_le_pow_right₀ (by linarith) hstep) (by positivity) (by positivity)
          rw [Nat.cast_succ]
          linarith
        _ = _ := by rw [Nat.cast_succ]

end PolynomialSystems
