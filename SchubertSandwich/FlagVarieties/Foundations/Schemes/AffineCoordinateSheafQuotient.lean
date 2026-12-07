import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateQuotientCoverDescent
import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafLocalFiniteFree

/-!
# The module quotient determined by an affine sheaf quotient

The free source retains its coordinate labelling. The sheaf epimorphism and quasicoherence
imply surjectivity of the affine module map. The associated-sheaf source equation is the
tilde adjunction triangle.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits QuotientPair
universe u
variable (A : CommRingCat.{u}) {n : ℕ} {M : (Spec A).Modules}

/-- The canonical free source in affine global sections. -/
def coordinateFreeGlobalIso (n : ℕ) :
    ModuleCat.of A (Fin n → A) ≅
      moduleSpecΓFunctor.obj (coordinateFreeSheaf (Spec A) n) :=
  asIso ((tilde.adjunction (R := A)).unit.app (ModuleCat.of A (Fin n → A))) ≪≫
    moduleSpecΓFunctor.mapIso (coordinateTildeFreeIso A n)

/-- The affine module map of the given original quotient sheaf map. -/
def affineCoordinateQuotientMap (q : coordinateFreeSheaf (Spec A) n ⟶ M) :
    (Fin n → A) →ₗ[A] sheafGlobalModule M :=
  ((coordinateFreeGlobalIso A n).hom ≫ moduleSpecΓFunctor.map q).hom

/-- An epimorphic quotient of the coordinate free sheaf induces a surjective map on affine
coordinates. -/
theorem affineCoordinateQuotientMap_surjective [M.IsQuasicoherent]
    (q : coordinateFreeSheaf (Spec A) n ⟶ M) [Epi q] :
    Function.Surjective (affineCoordinateQuotientMap A q) := by
  exact (sheafGlobalMap_surjective q).comp
    ((ModuleCat.epi_iff_surjective (coordinateFreeGlobalIso A n).hom).mp inferInstance)

/-- Associated sheafification recovers the original quotient source map. -/
@[reassoc]
theorem affineCoordinateQuotientMap_source
    (q : coordinateFreeSheaf (Spec A) n ⟶ M) :
    tilde.map (ModuleCat.ofHom (affineCoordinateQuotientMap A q)) ≫ M.fromTildeΓ =
      (coordinateTildeFreeIso A n).hom ≫ q := by
  let e : (tilde.functor A).obj (ModuleCat.of A (Fin n → A)) ≅
      coordinateFreeSheaf (Spec A) n := coordinateTildeFreeIso A n
  change ((tilde.adjunction (R := A)).homEquiv _ M).symm
    (((tilde.adjunction (R := A)).unit.app (ModuleCat.of A (Fin n → A)) ≫
      moduleSpecΓFunctor.map e.hom) ≫ moduleSpecΓFunctor.map q) = e.hom ≫ q
  rw [Category.assoc, ← Functor.map_comp]
  exact ((tilde.adjunction (R := A)).homEquiv _ M).symm_apply_apply (e.hom ≫ q)

variable [M.IsQuasicoherent] (q : coordinateFreeSheaf (Spec A) n ⟶ M) [Epi q]

/-- The quotient by the affine kernel is the global-section module. -/
def affineCoordinateQuotientEquiv :
    ((Fin n → A) ⧸ LinearMap.ker (affineCoordinateQuotientMap A q)) ≃ₗ[A]
      sheafGlobalModule M :=
  (affineCoordinateQuotientMap A q).quotKerEquivOfSurjective
    (affineCoordinateQuotientMap_surjective A q)

/-- A finite-projective rank-d affine quotient yields its coordinate
Grassmannian point with the unchanged ambient kernel. -/
def affineCoordinateGrassmannian (d : ℕ)
    [Module.Finite A (sheafGlobalModule M)] [Module.Projective A (sheafGlobalModule M)]
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (sheafGlobalModule M) p = d) :
    Module.Grassmannian A (Fin n → A) d where
  toSubmodule := LinearMap.ker (affineCoordinateQuotientMap A q)
  finite_quotient := Module.Finite.equiv (affineCoordinateQuotientEquiv A q).symm
  projective_quotient := Module.Projective.of_equiv (affineCoordinateQuotientEquiv A q).symm
  rankAtStalk_eq p := by
    rw [Module.rankAtStalk_eq_of_equiv (affineCoordinateQuotientEquiv A q), hrank]

end FlagVarieties.Foundations.QuotientCharts
