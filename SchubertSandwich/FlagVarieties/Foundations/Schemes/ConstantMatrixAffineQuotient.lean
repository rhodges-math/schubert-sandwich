import SchubertSandwich.FlagVarieties.Foundations.Schemes.ConstantMatrixSheaf
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedSheafBaseChangeCoordinates
import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineCoordinateSheafUniqueness

/-!
# Constant matrices on affine quotient coordinates

An invertible constant matrix acts on a coordinate quotient by inverse change of its free
source basis.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory

universe u
variable (A : CommRingCat.{u}) {n : ℕ} {M : (Spec A).Modules}

private theorem AffineCoordinate.quotientMap_coordinate_precomp
    (T : (Fin n → A) →ₗ[A] (Fin n → A))
    (q : coordinateFreeSheaf (Spec A) n ⟶ M) :
    affineCoordinateQuotientMap A (coordinateSheafMap A T ≫ q) =
      (affineCoordinateQuotientMap A q).comp T := by
  have he : ModuleCat.ofHom (affineCoordinateQuotientMap A
        (coordinateSheafMap A T ≫ q)) =
      ModuleCat.ofHom T ≫ ModuleCat.ofHom (affineCoordinateQuotientMap A q) := by
    let e : (tilde.functor A).obj (ModuleCat.of A (Fin n → A)) ≅
        coordinateFreeSheaf (Spec A) n := coordinateTildeFreeIso A n
    let t : ModuleCat.of A (Fin n → A) ⟶ ModuleCat.of A (Fin n → A) := ModuleCat.ofHom T
    change ((tilde.adjunction (R := A)).unit.app (ModuleCat.of A (Fin n → A)) ≫
        moduleSpecΓFunctor.map e.hom) ≫
      moduleSpecΓFunctor.map ((e.inv ≫ (tilde.functor A).map t ≫ e.hom) ≫ q) =
      t ≫ ((tilde.adjunction (R := A)).unit.app (ModuleCat.of A (Fin n → A)) ≫
        moduleSpecΓFunctor.map e.hom) ≫ moduleSpecΓFunctor.map q
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (moduleSpecΓFunctor.map e.hom),
      ← Functor.map_comp, e.hom_inv_id,
      (moduleSpecΓFunctor (R := A)).map_id, Category.id_comp]
    rw [← Category.assoc]
    have hnat :
        (tilde.adjunction (R := A)).unit.app (ModuleCat.of A (Fin n → A)) ≫
          moduleSpecΓFunctor.map ((tilde.functor A).map t) =
        t ≫ (tilde.adjunction (R := A)).unit.app (ModuleCat.of A (Fin n → A)) :=
      ((tilde.adjunction (R := A)).unit.naturality t).symm
    rw [hnat]
    simp only [Category.assoc]
  have hh := congrArg ModuleCat.Hom.hom he
  change affineCoordinateQuotientMap A (coordinateSheafMap A T ≫ q) =
    (affineCoordinateQuotientMap A q).comp T at hh
  exact hh

variable (L : Matrix (Fin n) (Fin n) A) (hL : IsUnit L)

private theorem ConstantMatrix.specIso_inv_eq_coordinateSheafMap :
    (constantMatrixSpecIso A L hL).inv = coordinateSheafMap A
      (L.toLinearEquiv' hL.invertible).symm.toLinearMap := by
  rfl

/-- The affine global-section quotient is precomposed with the
inverse of the original coordinate matrix action. -/
theorem AffineCoordinate.quotientMap_constantMatrix_inv
    (q : coordinateFreeSheaf (Spec A) n ⟶ M) :
    affineCoordinateQuotientMap A ((constantMatrixSpecIso A L hL).inv ≫ q) =
      (affineCoordinateQuotientMap A q).comp
        (L.toLinearEquiv' hL.invertible).symm.toLinearMap := by
  rw [ConstantMatrix.specIso_inv_eq_coordinateSheafMap]
  exact AffineCoordinate.quotientMap_coordinate_precomp A _ q

/-- Consequently its original ambient coordinate kernel is the image of
the original kernel under the *forward* matrix action. -/
theorem AffineCoordinate.quotientMap_constantMatrix_inv_ker
    (q : coordinateFreeSheaf (Spec A) n ⟶ M) :
    LinearMap.ker (affineCoordinateQuotientMap A
      ((constantMatrixSpecIso A L hL).inv ≫ q)) =
    Submodule.map (L.toLinearEquiv' hL.invertible).toLinearMap
      (LinearMap.ker (affineCoordinateQuotientMap A q)) := by
  rw [AffineCoordinate.quotientMap_constantMatrix_inv]
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    refine ⟨(L.toLinearEquiv' hL.invertible).symm x, hx, ?_⟩
    exact (L.toLinearEquiv' hL.invertible).apply_symm_apply x
  · rintro ⟨y, hy, rfl⟩
    change (affineCoordinateQuotientMap A q) y = 0 at hy
    change (affineCoordinateQuotientMap A q)
      ((L.toLinearEquiv' hL.invertible).symm
        ((L.toLinearEquiv' hL.invertible) y)) = 0
    simpa only [LinearEquiv.symm_apply_apply] using hy

end FlagVarieties.Foundations.QuotientCharts
