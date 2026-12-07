import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousScaling
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compactness of affine roots when the family has no roots at infinity -/

namespace PolynomialSystems

open MvPolynomial Set

variable {σ ι : Type*} [Fintype σ]

/-- Over a compact parameter set, affine roots form a compact graph if their homogenized
equations have no nonzero zero with zero chart denominator. -/
theorem isCompact_affine_roots (C : Set ℂ) (hC : IsCompact C)
    (f : ℂ → ι → MvPolynomial σ ℂ) (d : ι → ℕ)
    (hdegree : ∀ t i, (f t i).totalDegree ≤ d i)
    (hcontinuous : ∀ i, Continuous (fun z : ℂ × (Option σ → ℂ) =>
      aeval z.2 (homogenizeAt (d i) (f z.1 i))))
    (hinfinity : ∀ t ∈ C, ∀ v : Option σ → ℂ, v none = 0 →
      (∀ i, aeval v (homogenizeAt (d i) (f t i)) = 0) → v = 0) :
    IsCompact {z : ℂ × (σ → ℂ) | z.1 ∈ C ∧ ∀ i, aeval z.2 (f z.1 i) = 0} := by
  let G := {z : ℂ × (Option σ → ℂ) | z.1 ∈ C ∧ ‖z.2‖ = 1 ∧
    ∀ i, aeval z.2 (homogenizeAt (d i) (f z.1 i)) = 0}
  have hclosed : IsClosed {z : ℂ × (Option σ → ℂ) |
      ∀ i, aeval z.2 (homogenizeAt (d i) (f z.1 i)) = 0} := by
    rw [show {z : ℂ × (Option σ → ℂ) |
        ∀ i, aeval z.2 (homogenizeAt (d i) (f z.1 i)) = 0} =
        ⋂ i, {z | aeval z.2 (homogenizeAt (d i) (f z.1 i)) = 0} by ext z; simp]
    exact isClosed_iInter fun i => isClosed_eq (hcontinuous i) continuous_const
  have hG : IsCompact G := by
    have H := (hC.prod (isCompact_sphere (0 : Option σ → ℂ) 1)).inter_right hclosed
    convert H using 1
    ext z
    simp [G, and_assoc]
  have hdenom (z : ℂ × (Option σ → ℂ)) (hz : z ∈ G) : z.2 none ≠ 0 := by
    intro hzero
    have hv := hinfinity z.1 hz.1 z.2 hzero hz.2.2
    have hn := hz.2.1
    rw [hv, norm_zero] at hn
    exact zero_ne_one hn
  let a : ℂ × (Option σ → ℂ) → ℂ × (σ → ℂ) :=
    fun z => (z.1, fun i => z.2 (some i) / z.2 none)
  have ha : ContinuousOn a G := by
    refine continuous_fst.continuousOn.prodMk ?_
    apply continuousOn_pi.mpr
    intro i
    exact ((continuous_apply (some i)).comp continuous_snd).continuousOn.div
      (((continuous_apply none).comp continuous_snd).continuousOn) hdenom
  have himage : a '' G = {z : ℂ × (σ → ℂ) | z.1 ∈ C ∧ ∀ i, aeval z.2 (f z.1 i) = 0} := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hv.1, fun i => ?_⟩
      exact (aeval_homogenizeAt_eq_zero_iff _ (hdegree _ _) _ (hdenom v hv)).mp (hv.2.2 i)
    · rintro ⟨hz, hx⟩
      let y : Option σ → ℂ := projectiveLift 1 z.2
      have hy : y ≠ 0 := by
        intro he
        have hf : (1 : ℂ) = 0 := congrFun he none
        exact one_ne_zero hf
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let c : ℂ := ((‖y‖)⁻¹ : ℝ)
      have hc : c ≠ 0 := by
        change (((‖y‖)⁻¹ : ℝ) : ℂ) ≠ 0
        exact_mod_cast inv_ne_zero hpos.ne'
      let v : Option σ → ℂ := fun i => c * y i
      have hnorm : ‖v‖ = 1 := by
        change ‖c • y‖ = 1
        rw [norm_smul]
        rw [show ‖c‖ = |(‖y‖)⁻¹| from Complex.norm_real _,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀ hpos.ne']
      refine ⟨(z.1, v), ⟨hz, hnorm, fun i => ?_⟩, ?_⟩
      · change aeval (fun j => c * y j) (homogenizeAt (d i) (f z.1 i)) = 0
        rw [aeval_homogeneous_scale (homogenizeAt_isHomogeneous _ _),
          aeval_homogenizeAt_affine _ (hdegree _ _), hx i, mul_zero]
      · apply Prod.ext
        · rfl
        · funext i
          change c * z.2 i / (c * 1) = z.2 i
          rw [mul_one, mul_comm c, mul_div_cancel_right₀ _ hc]
  rw [← himage]
  exact hG.image_of_continuousOn ha

end PolynomialSystems
