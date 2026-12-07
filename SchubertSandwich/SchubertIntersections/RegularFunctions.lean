import SchubertSandwich.SchubertIntersections.MatrixFlagContinuity
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Analytic evaluation of regular functions on the general linear group

Each element of the determinant localization is a polynomial divided by a
power of the determinant. Its evaluation on complex invertible matrices is
therefore continuous in the usual analytic topology.

## Main results

* `glPointOfMatrix_algebraMap` computes evaluation on matrix polynomials.
* `continuous_glPointOfMatrix_apply` gives continuity for every regular function.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

variable {R : Type} [CommRing R] [Algebra R ℂ]

/-- Evaluation of a matrix polynomial through the determinant localization is
ordinary evaluation. -/
theorem glPointOfMatrix_algebraMap {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (p : MvPolynomial (Fin n × Fin n) R) :
    glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
      (algebraMap (MvPolynomial (Fin n × Fin n) R) (GLCoord R n) p) =
        MvPolynomial.aeval (fun ij => g ij.1 ij.2) p := by
  simp only [glPointOfMatrix, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl

/-- Every regular function on the general linear group evaluates continuously on
complex matrices. -/
theorem continuous_glPointOfMatrix_apply {n : ℕ} (f : GLCoord R n) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) f) := by
  let Δ := Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R)
  obtain ⟨m, p, hp⟩ := IsLocalization.Away.surj Δ f
  have hformula (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) f =
          MvPolynomial.aeval (fun ij => g ij.1 ij.2) p /
            (g : Matrix (Fin n) (Fin n) ℂ).det ^ m := by
    apply (eq_div_iff (pow_ne_zero m g.det_ne_zero)).mpr
    have h := congrArg (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) hp
    rw [map_mul, map_pow, glPointOfMatrix_algebraMap, glPointOfMatrix_algebraMap] at h
    have hdet : MvPolynomial.aeval (fun ij => g ij.1 ij.2) Δ =
        (g : Matrix (Fin n) (Fin n) ℂ).det := by
      rw [show Δ = Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) R) from rfl,
        AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval]
    rwa [hdet] at h
  have hpcont : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      MvPolynomial.aeval (fun ij => g ij.1 ij.2) p) := by
    simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
    exact (p.map (algebraMap R ℂ)).continuous_eval.comp (continuous_pi fun ij =>
      Units.continuous_val.matrix_elem ij.1 ij.2)
  have hdetcont : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      (g : Matrix (Fin n) (Fin n) ℂ).det) := Units.continuous_val.matrix_det
  exact (hpcont.div (hdetcont.pow m) (fun g => pow_ne_zero m g.det_ne_zero)).congr
    fun g => (hformula g).symm

end SchubertIntersections
