import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Quadratic affine approximation bounds

A Lipschitz derivative gives a quadratic remainder with coefficient one half. Combining
that estimate with errors in the center value and linear map gives an affine enclosure.
-/

namespace CubeCovers

open Set Metric MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The total affine error from a center value, a linear map, and a Lipschitz derivative. -/
noncomputable def affineError (δ K r : ℝ) : ℝ := δ + δ * r + K * r ^ 2 / 2

/-- A Lipschitz derivative on a convex set gives the quadratic Taylor remainder bound. -/
theorem norm_affine_remainder_le {F₀ : E → F} {s : Set E} {q x : E} {K : ℝ}
    (hs : Convex ℝ s) (hq : q ∈ s) (hx : x ∈ s)
    (hdiff : ∀ z ∈ s, DifferentiableAt ℝ F₀ z)
    (hderiv : ∀ z ∈ s, ‖fderiv ℝ F₀ z - fderiv ℝ F₀ q‖ ≤ K * ‖z - q‖) :
    ‖F₀ x - F₀ q - fderiv ℝ F₀ q (x - q)‖ ≤ K * ‖x - q‖ ^ 2 / 2 := by
  let v := x - q
  let g : ℝ → F := fun t => F₀ (q + t • v) - (F₀ q + t • fderiv ℝ F₀ q v)
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, q + t • v ∈ s := by
    intro t ht
    have h := hs hq hx (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    convert h using 1
    dsimp only [v]
    module
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ F₀ (q + t • v) - fderiv ℝ F₀ q) v) t := by
    intro t ht
    have hp : HasDerivAt (fun a : ℝ => q + a • v) v t := by
      simpa only [one_smul, zero_add, Pi.add_apply, id_eq] using
        (hasDerivAt_const t q).fun_add ((hasDerivAt_id t).smul_const v)
    have hl : HasDerivAt (fun a : ℝ => F₀ q + a • fderiv ℝ F₀ q v)
        (fderiv ℝ F₀ q v) t := by
      simpa only [one_smul, zero_add, Pi.add_apply, id_eq] using
        (hasDerivAt_const t (F₀ q)).fun_add
          ((hasDerivAt_id t).smul_const (fderiv ℝ F₀ q v))
    exact ((hdiff _ (hpath t ht)).hasFDerivAt.comp_hasDerivAt t hp).fun_sub hl
  have hspeed : ∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv g t‖ ≤ K * t * ‖v‖ ^ 2 := by
    intro t ht
    rw [(hD t ⟨ht.1.le, ht.2.le⟩).deriv]
    have hb := (fderiv ℝ F₀ (q + t • v) - fderiv ℝ F₀ q).le_opNorm v
    have hd := hderiv _ (hpath t ⟨ht.1.le, ht.2.le⟩)
    have hp : ‖q + t • v - q‖ = t * ‖v‖ := by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [hp] at hd
    calc
      ‖(fderiv ℝ F₀ (q + t • v) - fderiv ℝ F₀ q) v‖ ≤
          ‖fderiv ℝ F₀ (q + t • v) - fderiv ℝ F₀ q‖ * ‖v‖ := hb
      _ ≤ K * (t * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = K * t * ‖v‖ ^ 2 := by ring
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hdiffg : DifferentiableOn ℝ g (Ioo (0 : ℝ) 1) :=
    fun t ht => (hD t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hestimate := norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one hcont hdiffg
    (Filter.Eventually.of_forall hspeed)
    (show IntervalIntegrable (fun t : ℝ => K * t * ‖v‖ ^ 2) volume 0 1 from
      (by fun_prop : Continuous (fun t : ℝ => K * t * ‖v‖ ^ 2)).intervalIntegrable 0 1)
  have hintegral : (∫ t : ℝ in 0..1, K * t * ‖v‖ ^ 2) = K * ‖v‖ ^ 2 / 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_id]
    ring
  rw [hintegral] at hestimate
  simpa only [g, v, one_smul, zero_smul, add_zero, add_sub_cancel, sub_self,
    sub_zero, sub_add_eq_sub_sub] using hestimate

/-- Certified center and derivative approximations give a uniform affine enclosure error. -/
theorem norm_affine_error_le {F₀ : E → F} {s : Set E} {q x : E}
    {A : E →L[ℝ] F} {f : F} {δ K r : ℝ} (hs : Convex ℝ s)
    (hq : q ∈ s) (hx : x ∈ s) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hradius : ‖x - q‖ ≤ r)
    (hdiff : ∀ z ∈ s, DifferentiableAt ℝ F₀ z)
    (hderiv : ∀ z ∈ s, ‖fderiv ℝ F₀ z - fderiv ℝ F₀ q‖ ≤ K * ‖z - q‖)
    (hvalue : ‖F₀ q - f‖ ≤ δ) (hlinear : ‖fderiv ℝ F₀ q - A‖ ≤ δ) :
    ‖F₀ x - f - A (x - q)‖ ≤ affineError δ K r := by
  have hrnonneg := (norm_nonneg (x - q)).trans hradius
  have hquadratic : ‖F₀ x - F₀ q - fderiv ℝ F₀ q (x - q)‖ ≤ K * r ^ 2 / 2 := by
    refine (norm_affine_remainder_le hs hq hx hdiff hderiv).trans ?_
    gcongr
  have hlinear' : ‖(fderiv ℝ F₀ q - A) (x - q)‖ ≤ δ * r := by
    calc
      ‖(fderiv ℝ F₀ q - A) (x - q)‖ ≤ ‖fderiv ℝ F₀ q - A‖ * ‖x - q‖ :=
        (fderiv ℝ F₀ q - A).le_opNorm (x - q)
      _ ≤ δ * ‖x - q‖ := mul_le_mul_of_nonneg_right hlinear (norm_nonneg _)
      _ ≤ δ * r := mul_le_mul_of_nonneg_left hradius hδ
  calc
    ‖F₀ x - f - A (x - q)‖ =
        ‖(F₀ x - F₀ q - fderiv ℝ F₀ q (x - q)) + (F₀ q - f) +
          (fderiv ℝ F₀ q - A) (x - q)‖ := by
      congr 1
      simp only [sub_apply]
      abel
    _ ≤ (K * r ^ 2 / 2 + δ) + δ * r :=
      norm_add_le_of_le (norm_add_le_of_le hquadratic hvalue) hlinear'
    _ = affineError δ K r := by unfold affineError; ring

end CubeCovers
