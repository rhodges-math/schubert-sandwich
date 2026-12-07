
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.LocallyConstant.Basic

/-! # Uniqueness of a continuous lift of the angle modulo π -/

namespace PolynomialSystems

open Complex Filter Set
open scoped Topology

private theorem phase_difference_integral {f g : ℝ}
    (h : exp (2 * (f : ℂ) * I) = exp (2 * (g : ℂ) * I)) :
    ∃ k : ℤ, f - g = (k : ℝ) * Real.pi := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have h' := congrArg Complex.im hk
  norm_num [Complex.mul_im, Complex.mul_re] at h'
  linear_combination h' / 2

/-- Two continuous angles with the same double-angle exponential have equal increments
on a preconnected domain. -/
theorem phase_increment_eq {s : Set ℝ} (hs : IsPreconnected s) {f g : ℝ → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hexp : ∀ t ∈ s, exp (2 * (f t : ℂ) * I) = exp (2 * (g t : ℂ) * I))
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : f b - f a = g b - g a := by
  let difference := fun t : s => f t - g t
  have hcont : Continuous difference :=
    (continuousOn_iff_continuous_domRestrict.mp (hf.sub hg))
  have hval (t : s) : ∃ k : ℤ, difference t = (k : ℝ) * Real.pi :=
    phase_difference_integral (hexp t.val t.property)
  have hloc : IsLocallyConstant difference := by
    apply (IsLocallyConstant.iff_eventually_eq difference).mpr
    intro t
    have hnear : ∀ᶠ u in 𝓝 t, dist (difference u) (difference t) < Real.pi := by
      have hball : ∀ᶠ u in 𝓝 t, difference u ∈ Metric.ball (difference t) Real.pi :=
        hcont.continuousAt (Metric.ball_mem_nhds _ Real.pi_pos)
      simpa only [Metric.mem_ball] using hball
    obtain ⟨k, hk⟩ := hval t
    filter_upwards [hnear] with u hu
    obtain ⟨j, hj⟩ := hval u
    rw [Real.dist_eq, hj, hk, ← sub_mul, abs_mul, abs_of_pos Real.pi_pos] at hu
    have hu' : |(j : ℝ) - (k : ℝ)| < 1 :=
      (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp (by simpa only [one_mul] using hu)
    have hleft : (-1 : ℤ) < j - k := by exact_mod_cast (abs_lt.mp hu').1
    have hright : j - k < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hu').2
    rw [hj, hk, show j = k by omega]
  let _ : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have heq := hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
  dsimp only [difference] at heq
  linarith

end PolynomialSystems
