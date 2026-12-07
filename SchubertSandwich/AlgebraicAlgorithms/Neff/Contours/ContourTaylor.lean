import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Cauchy's estimate on a half-radius Taylor disk -/

namespace PolynomialSystems

open Complex Set Metric Finset

noncomputable section

/-- The Taylor coefficient at the chosen center. -/
def contourTaylorCoeff (f : ℂ → ℂ) (center : ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f center / (j.factorial : ℂ)

/-- The Taylor polynomial of degree at most `degree` evaluated at a point. -/
def contourTaylor (f : ℂ → ℂ) (center : ℂ) (degree : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (degree + 1), contourTaylorCoeff f center j * (z - center) ^ j

private theorem contourTaylorCoeff_bound {f : ℂ → ℂ} {center : ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball center R))
    (hM : ∀ z ∈ sphere center R, ‖f z‖ ≤ M) (j : ℕ) :
    ‖contourTaylorCoeff f center j‖ ≤ M / R ^ j := by
  rw [contourTaylorCoeff, norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  apply (div_le_iff₀ hfac).mpr
  convert Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hf hM using 1
  ring

private theorem hasSum_half_geom_tail (M : ℝ) (degree : ℕ) :
    HasSum (fun i : ℕ => M * (1 / 2 : ℝ) ^ (i + (degree + 1))) (M * (1 / 2 : ℝ) ^ degree) := by
  have hhalf : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ i) 2 := by
    convert hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num) using 1
    norm_num
  convert hhalf.mul_left (M * (1 / 2 : ℝ) ^ (degree + 1)) using 1
  · funext i
    rw [pow_add]
    ring
  · rw [pow_succ]
    ring

/-- On the disk of half the Cauchy radius, the degree-`t` error is at most `M / 2^t`. -/
theorem contourTaylor_remainder_le {f : ℂ → ℂ} {center z : ℂ} {d M : ℝ}
    (hd : 0 < d) (hMnonneg : 0 ≤ M) (hf : DiffContOnCl ℂ f (ball center (2 * d)))
    (hM : ∀ w ∈ sphere center (2 * d), ‖f w‖ ≤ M) (hz : ‖z - center‖ ≤ d)
    (degree : ℕ) : ‖f z - contourTaylor f center degree z‖ ≤ M * (1 / 2 : ℝ) ^ degree := by
  have hR : 0 < 2 * d := by positivity
  have hzball : z ∈ ball center (2 * d) := by
    rw [mem_ball_iff_norm]
    linarith
  let terms := fun j : ℕ => contourTaylorCoeff f center j * (z - center) ^ j
  have hseries : HasSum terms (f z) := by
    convert Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hzball using 1
    funext j
    simp only [terms, contourTaylorCoeff, smul_eq_mul, div_eq_mul_inv]
    ring
  have hterm (j : ℕ) : ‖terms j‖ ≤ M * (1 / 2 : ℝ) ^ j := by
    simp only [terms, norm_mul, norm_pow]
    calc
      ‖contourTaylorCoeff f center j‖ * ‖z - center‖ ^ j ≤ (M / (2 * d) ^ j) * d ^ j :=
        mul_le_mul (contourTaylorCoeff_bound hR hf hM j)
          (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
      _ = M * (d ^ j / (2 * d) ^ j) := by simp only [div_eq_mul_inv]; ring
      _ = M * (1 / 2 : ℝ) ^ j := by
        rw [← div_pow, show d / (2 * d) = 1 / 2 by field_simp [hd.ne']]
  have htail : f z - contourTaylor f center degree z = ∑' i : ℕ, terms (i + (degree + 1)) := by
    have h := hseries.summable.sum_add_tsum_nat_add (degree + 1)
    rw [hseries.tsum_eq] at h
    change f z - (∑ j ∈ range (degree + 1), terms j) = _
    rw [← h, add_sub_cancel_left]
  have hgeom := hasSum_half_geom_tail M degree
  have hs : Summable (fun i : ℕ => ‖terms (i + (degree + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hterm (i + (degree + 1)))
      hgeom.summable
  rw [htail]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (fun i => hterm (i + (degree + 1))) hgeom.summable).trans_eq hgeom.tsum_eq)

end

end PolynomialSystems
