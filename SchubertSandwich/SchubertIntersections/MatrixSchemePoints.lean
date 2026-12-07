import SchubertSandwich.SchubertIntersections.ZariskiTopology

/-!
# Matrix inverses as general linear scheme points

Evaluation of the inverse-matrix antipode is evaluation at the inverse matrix.
Consequently scheme inversion agrees with the inverse of each complex
invertible matrix.

## Main results

* `glPointOfMatrix_comp_antipode` identifies the inverse coordinate-algebra point.
* `glSchemePoint_inv` identifies inversion of the corresponding scheme point.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry CategoryTheory FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

/-- The inverse-matrix antipode evaluates as the inverse of the given invertible matrix. -/
theorem glPointOfMatrix_comp_antipode {R : Type} [CommRing R] [Algebra R ℂ] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)).comp
        (TauCeti.GeneralLinear.antipode R n) =
      glPointOfMatrix R ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp (g⁻¹).isUnit) := by
  let k := glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hleft : ((genericMatrix R n)⁻¹).map k * (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) (GLCoord R n) => M.map k)
      (Matrix.nonsing_inv_mul (genericMatrix R n)
        (TauCeti.GeneralLinear.isUnit_det_localizedGenericMatrix R n))
    simpa only [k, Matrix.map_mul, map_zero, map_one, Matrix.map_one,
      genericMatrix_map_glPointOfMatrix] using h
  have hright : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using
      congrArg (fun q : Matrix.GeneralLinearGroup (Fin n) ℂ =>
        (q : Matrix (Fin n) (Fin n) ℂ)) (inv_mul_cancel g)
  have hinv := Matrix.left_inv_eq_left_inv hleft hright
  apply genericMatrix_algHom_ext
  calc
    (genericMatrix R n).map (k.comp (TauCeti.GeneralLinear.antipode R n)) =
        ((genericMatrix R n).map (TauCeti.GeneralLinear.antipode R n)).map k := by
      rw [Matrix.map_map]
      rfl
    _ = ((genericMatrix R n)⁻¹).map k := by
      rw [genericMatrix, TauCeti.GeneralLinear.map_antipode_localizedGenericMatrix]
    _ = _ := hinv
    _ = _ := (genericMatrix_map_glPointOfMatrix R _ _).symm

/-- General linear scheme inversion agrees with inverse complex matrix evaluation. -/
theorem glSchemePoint_inv {R : Type} [CommRing R] [Algebra R ℂ] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    GLScheme.point R n (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) ≫
        (GrpObj.inv (X := GLOver R n)).left =
      GLScheme.point R n (glPointOfMatrix R
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp (g⁻¹).isUnit)) := by
  simp only [GLScheme.point, generalLinearGroupPoint, TauCeti.GeneralLinear.groupScheme_inv_left,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc]
  apply (cancel_mono (TauCeti.GeneralLinear.groupSchemeSpecIso R n).inv).2
  rw [← Spec.map_comp, Spec.map_inj, ← CommRingCat.ofHom_comp]
  exact congrArg (fun k : GLCoord R n →ₐ[R] ℂ => CommRingCat.ofHom k.toRingHom)
    (glPointOfMatrix_comp_antipode g)

/-- The linear equivalence of a matrix scheme point is multiplication by that same matrix. -/
theorem pointEquiv_glPointOfMatrix {R : Type} [CommRing R] [Algebra R ℂ] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    GLScheme.pointEquiv R n (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) =
        (g : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' g.isUnit.invertible := by
  apply LinearEquiv.toLinearMap_injective
  change Matrix.toLin' (GLScheme.pointMatrix R n
    (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit))) =
        Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℂ)
  rw [pointMatrix_glPointOfMatrix]

end SchubertIntersections
