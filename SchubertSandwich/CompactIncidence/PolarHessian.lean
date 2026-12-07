import SchubertSandwich.CompactIncidence.PolarDifferential
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # The second differential of a polar rotation

Smoothness of the full derivative gives smooth coordinate derivatives. Their explicit
mixed formulas then determine the second differential on arbitrary real directions.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

private theorem contDiff_radial_pair :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => polarRadialDeriv p.1 p.2) := by
  have hD := (contDiff_polarMap 2).fderiv_right (m := 1) (by norm_num)
  have hcoordinate : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ polarMap p (1, 0)) :=
    hD.clm_apply contDiff_const
  simpa only [fderiv_polarMap_apply, one_smul, zero_smul, add_zero] using hcoordinate

private theorem contDiff_angular_pair :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => polarAngularDeriv p.1 p.2) := by
  have hD := (contDiff_polarMap 2).fderiv_right (m := 1) (by norm_num)
  have hcoordinate : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ polarMap p (0, 1)) :=
    hD.clm_apply contDiff_const
  simpa only [fderiv_polarMap_apply, one_smul, zero_smul, zero_add] using hcoordinate

/-- The derivative of the radial matrix derivative is determined by its second partials. -/
theorem fderiv_polarRadialDeriv_apply (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => polarRadialDeriv q.1 q.2) p v =
      v.1 • polarRadialSecond p.1 p.2 + v.2 • polarMixedDeriv p.1 p.2 := by
  exact fderiv_prod_apply_of_partials (contDiff_radial_pair.differentiable (by norm_num) p)
    (hasDerivAt_polarRadialDeriv_radial p.1 p.2)
    (hasDerivAt_polarRadialDeriv_angular p.1 p.2) v

/-- The derivative of the angular matrix derivative is determined by its second partials. -/
theorem fderiv_polarAngularDeriv_apply (p v : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => polarAngularDeriv q.1 q.2) p v =
      v.1 • polarMixedDeriv p.1 p.2 + v.2 • polarAngularSecond p.1 p.2 := by
  exact fderiv_prod_apply_of_partials (contDiff_angular_pair.differentiable (by norm_num) p)
    (hasDerivAt_polarAngularDeriv_radial p.1 p.2)
    (hasDerivAt_polarAngularDeriv_angular p.1 p.2) v

/-- The second polar differential has the four radial/angular Hessian entries. -/
theorem fderiv_fderiv_polarMap_apply (p v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ polarMap q v) p w =
      v.1 • (w.1 • polarRadialSecond p.1 p.2 + w.2 • polarMixedDeriv p.1 p.2) +
      v.2 • (w.1 • polarMixedDeriv p.1 p.2 + w.2 • polarAngularSecond p.1 p.2) := by
  have hfunction : (fun q => fderiv ℝ polarMap q v) =
      fun q : ℝ × ℝ => v.1 • polarRadialDeriv q.1 q.2 +
        v.2 • polarAngularDeriv q.1 q.2 := funext fun q => fderiv_polarMap_apply q v
  have hsum : HasFDerivAt (fun q : ℝ × ℝ => v.1 • polarRadialDeriv q.1 q.2 +
      v.2 • polarAngularDeriv q.1 q.2)
      (v.1 • fderiv ℝ (fun q : ℝ × ℝ => polarRadialDeriv q.1 q.2) p +
        v.2 • fderiv ℝ (fun q : ℝ × ℝ => polarAngularDeriv q.1 q.2) p) p :=
    ((contDiff_radial_pair.differentiable (by norm_num) p).hasFDerivAt.fun_const_smul
      v.1).fun_add
        ((contDiff_angular_pair.differentiable (by norm_num) p).hasFDerivAt.fun_const_smul v.2)
  rw [hfunction, hsum.fderiv]
  change v.1 • fderiv ℝ (fun q : ℝ × ℝ => polarRadialDeriv q.1 q.2) p w +
    v.2 • fderiv ℝ (fun q : ℝ × ℝ => polarAngularDeriv q.1 q.2) p w = _
  rw [fderiv_polarRadialDeriv_apply, fderiv_polarAngularDeriv_apply]

end CompactIncidence
