import SchubertSandwich.CompactIncidence.AngularBounds
import SchubertSandwich.CompactIncidence.PolarSmoothness
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Directional derivatives of selected phase coordinates

Selecting a source coordinate and then applying a full-turn phase has explicit first
and second directional derivatives. These formulas also cover inactive directions.
-/

namespace CompactIncidence

variable {ι : Type*} [Fintype ι]

open scoped Matrix.Norms.Frobenius

/-- The phase of one selected coordinate has the expected directional derivative. -/
theorem fderiv_unitPhase_coordinate (a : ι) (x v : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ => unitPhase (y a)) x v =
      v a • unitPhaseDeriv (x a) := by
  have hc : HasFDerivAt unitPhase
      ((1 : ℝ →L[ℝ] ℝ).smulRight (unitPhaseDeriv (x a))) (x a) :=
    (hasDerivAt_unitPhase (x a)).hasFDerivAt
  have hp : HasFDerivAt (𝕜 := ℝ) (fun y : ι → ℝ => y a)
      (ContinuousLinearMap.proj (R := ℝ) a) x := hasFDerivAt_apply (𝕜 := ℝ) a x
  have h := (hc.comp x hp).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    ContinuousLinearMap.proj_apply] using
    congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L v) h

/-- The first angular derivative has the corresponding second directional derivative. -/
theorem fderiv_unitPhaseDeriv_coordinate (a : ι) (x v : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ => unitPhaseDeriv (y a)) x v =
      v a • unitPhaseSecond (x a) := by
  have hc : HasFDerivAt unitPhaseDeriv
      ((1 : ℝ →L[ℝ] ℝ).smulRight (unitPhaseSecond (x a))) (x a) :=
    (hasDerivAt_unitPhaseDeriv (x a)).hasFDerivAt
  have hp : HasFDerivAt (𝕜 := ℝ) (fun y : ι → ℝ => y a)
      (ContinuousLinearMap.proj (R := ℝ) a) x := hasFDerivAt_apply (𝕜 := ℝ) a x
  have h := (hc.comp x hp).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    ContinuousLinearMap.proj_apply] using
    congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L v) h

/-- Terminal phase diagonals are smooth after any selection of source coordinates. -/
theorem contDiff_phaseDiagonal_coordinates {n : ℕ} (φ : Fin n → ι) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun x : ι → ℝ => phaseDiagonal (fun j => x (φ j))) :=
  (contDiff_phaseDiagonal k).comp
    (contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (φ j))

/-- The first differential of a phase diagonal differentiates its diagonal entries. -/
theorem fderiv_phaseDiagonal_coordinates {n : ℕ} (φ : Fin n → ι) (x v : ι → ℝ) :
    fderiv ℝ (fun y : ι → ℝ => phaseDiagonal (fun k => y (φ k))) x v =
      Matrix.diagonal (fun k => v (φ k) • unitPhaseDeriv (x (φ k))) := by
  have hf := (contDiff_phaseDiagonal_coordinates φ 1).differentiable (by norm_num) x
  ext r c
  rw [← fderiv_matrix_entry hf r c v]
  by_cases hrc : r = c
  · subst c
    simpa only [phaseDiagonal, Matrix.diagonal_apply_eq] using
      fderiv_unitPhase_coordinate (φ r) x v
  · simp only [phaseDiagonal, Matrix.diagonal_apply_ne _ hrc, fderiv_const_apply,
      zero_apply]

/-- The second differential of a phase diagonal has only diagonal scalar second derivatives. -/
theorem fderiv_fderiv_phaseDiagonal_coordinates {n : ℕ} (φ : Fin n → ι)
    (x v w : ι → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ
      (fun z : ι → ℝ => phaseDiagonal (fun k => z (φ k))) y v) x w =
      Matrix.diagonal (fun k => v (φ k) • (w (φ k) • unitPhaseSecond (x (φ k)))) := by
  have hf := contDiff_phaseDiagonal_coordinates φ 2
  have hD : Differentiable ℝ (fun y => fderiv ℝ
      (fun z : ι → ℝ => phaseDiagonal (fun k => z (φ k))) y v) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  ext r c
  rw [← fderiv_matrix_entry (hD x) r c w]
  have hfirst : (fun y => fderiv ℝ
      (fun z : ι → ℝ => phaseDiagonal (fun k => z (φ k))) y v r c) =
      fun y => Matrix.diagonal (fun k => v (φ k) • unitPhaseDeriv (y (φ k))) r c := by
    funext y
    exact congrArg (fun M => M r c) (fderiv_phaseDiagonal_coordinates φ y v)
  rw [hfirst]
  by_cases hrc : r = c
  · subst c
    simp only [Matrix.diagonal_apply_eq]
    have hc : HasFDerivAt unitPhaseDeriv
        ((1 : ℝ →L[ℝ] ℝ).smulRight (unitPhaseSecond (x (φ r)))) (x (φ r)) :=
      (hasDerivAt_unitPhaseDeriv (x (φ r))).hasFDerivAt
    have hp : HasFDerivAt (𝕜 := ℝ) (fun y : ι → ℝ => y (φ r))
        (ContinuousLinearMap.proj (R := ℝ) (φ r)) x :=
      hasFDerivAt_apply (𝕜 := ℝ) (φ r) x
    have hd := hc.comp x hp
    have hd' : DifferentiableAt ℝ (fun y : ι → ℝ => unitPhaseDeriv (y (φ r))) x :=
      hd.differentiableAt
    rw [fderiv_fun_const_smul hd', smul_apply,
      fderiv_unitPhaseDeriv_coordinate]
  · simp only [Matrix.diagonal_apply_ne _ hrc, fderiv_const_apply, zero_apply]

end CompactIncidence
