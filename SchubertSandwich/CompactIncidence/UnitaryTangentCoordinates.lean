import SchubertSandwich.CompactIncidence.UnitaryTargets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Tangent coordinates at a unitary target

Right translation to the identity followed by imaginary Hermitian coordinates is a local
coordinate chart. Its derivative is invertible precisely when the ambient incidence derivative
is injective, since the positive unitary branch supplies the local inverse chart.
-/

noncomputable section

namespace CompactIncidence

open Set Filter Schubert.FinPermutation
open scoped Topology Matrix.Norms.Frobenius

/-- The real target coordinates after translating a unitary pair to the identity. -/
def unitaryTranslateCoords {n : ℕ} (G : UnitaryPair n)
    (M : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    Fin (2 * (n * n)) → ℝ :=
  targetCoords (M.1 * (G.1⁻¹).val, M.2 * (G.2⁻¹).val)

/-- Right-translated target coordinates are smooth functions of the ambient matrices. -/
theorem contDiff_unitaryTranslateCoords {n : ℕ} (G : UnitaryPair n) (k : WithTop ℕ∞) :
    ContDiff ℝ k (unitaryTranslateCoords G) :=
  (contDiff_targetCoords k).comp
    ((contDiff_matrix_mul contDiff_fst contDiff_const).prodMk
      (contDiff_matrix_mul contDiff_snd contDiff_const))

/-- At a unitary fiber point, ambient injectivity gives an isomorphism in target coordinates. -/
theorem unitaryCoordinateDerivative_regular {n : ℕ} (hn : 0 < n)
    (W : (Fin (2 * (n * n)) → ℝ) →
      Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ)
    (hW : ContDiff ℝ 1 W)
    (hunit : ∀ z, (W z).1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (W z).2 ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (x : Fin (2 * (n * n)) → ℝ) (G : UnitaryPair n)
    (hpoint : W x = (G.1.val, G.2.val))
    (hinj : Function.Injective (fderiv ℝ W x)) :
    (fderiv ℝ (unitaryTranslateCoords G ∘ W) x).det ≠ 0 := by
  let V := fun z => ((W z).1 * (G.1⁻¹).val, (W z).2 * (G.2⁻¹).val)
  let f := unitaryTranslateCoords G ∘ W
  have hV : ContDiff ℝ 1 V :=
    (contDiff_matrix_mul hW.fst contDiff_const).prodMk
      (contDiff_matrix_mul hW.snd contDiff_const)
  have hf : ContDiff ℝ 1 f := (contDiff_unitaryTranslateCoords G 1).comp hW
  have hVx : V x = (1, 1) := by
    rw [show V x = (G.1.val * (G.1⁻¹).val, G.2.val * (G.2⁻¹).val) from
      congrArg (fun M => (M.1 * (G.1⁻¹).val, M.2 * (G.2⁻¹).val)) hpoint]
    change ((G.1 * G.1⁻¹).val, (G.2 * G.2⁻¹).val) = _
    simp
  have hfx : f x = 0 := by
    change targetCoords (V x) = 0
    rw [hVx, targetCoords_identity]
  have hnear : ∀ᶠ z in 𝓝 x, f z ∈ targetBox n := by
    apply hf.continuous.continuousAt
    apply (isOpen_targetBox n).mem_nhds
    rw [hfx]
    exact zero_mem_targetBox n
  have hgate : ∀ᶠ z in 𝓝 x,
      squaredIdentityDistance (V z).1 + squaredIdentityDistance (V z).2 < (1 / 2 : ℝ) := by
    have hc := (contDiff_squaredIdentityDistance 0).continuous.comp hV.continuous.fst
    have hc' := (contDiff_squaredIdentityDistance 0).continuous.comp hV.continuous.snd
    apply (hc.add hc').continuousAt.eventually_lt_const
    change squaredIdentityDistance (V x).1 + squaredIdentityDistance (V x).2 < (1 / 2 : ℝ)
    rw [hVx]
    norm_num [squaredIdentityDistance_one]
  let R : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →L[ℝ]
      (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :=
    ((LinearMap.mulRight ℝ G.1.val).prodMap (LinearMap.mulRight ℝ G.2.val)).toContinuousLinearMap
  have hlocal : W =ᶠ[𝓝 x] R ∘ positiveTargetChart ∘ f := by
    filter_upwards [hnear, hgate] with z hz hgz
    have hu := hunit z
    have hv : V z = positiveTargetChart (f z) :=
      (positiveTargetChart_gated_iff hn hz
        (Submonoid.mul_mem _ hu.1 (G.1⁻¹).prop)
        (Submonoid.mul_mem _ hu.2 (G.2⁻¹).prop)).mp ⟨rfl, hgz⟩
    have hcancel₁ : (G.1⁻¹).val * G.1.val = 1 := by
      change ((G.1⁻¹) * G.1).val = _
      rw [inv_mul_cancel]
      rfl
    have hcancel₂ : (G.2⁻¹).val * G.2.val = 1 := by
      change ((G.2⁻¹) * G.2).val = _
      rw [inv_mul_cancel]
      rfl
    have hback : R (V z) = W z := by
      change ((W z).1 * (G.1⁻¹).val * G.1.val,
        (W z).2 * (G.2⁻¹).val * G.2.val) = W z
      rw [mul_assoc, mul_assoc, hcancel₁, hcancel₂, mul_one, mul_one]
    exact hback.symm.trans (congrArg R hv)
  have hchart := (positiveTargetChart_analyticOn hn 0 (zero_mem_targetBox n)).differentiableAt
  have hcomp := fderiv_comp x
    (R.differentiableAt.comp (f x) (hfx ▸ hchart)) (hf.differentiable (by norm_num) x)
  have hderiv : fderiv ℝ W x =
      (fderiv ℝ (R ∘ positiveTargetChart) (f x)).comp (fderiv ℝ f x) :=
    hlocal.fderiv_eq.trans hcomp
  intro hdet
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet)
  apply LinearMap.ker_eq_bot.mpr
  intro a b hab
  apply hinj
  rw [hderiv]
  exact congrArg (fderiv ℝ (R ∘ positiveTargetChart) (f x)) hab

end CompactIncidence
