import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineCoordinateSheafQuotient

/-!
# Source-preserving presentation of an affine quotient sheaf

The kernel is taken in the original finite-coordinate module, and the
associated quotient is identified with the given sheaf by its
global sections and the tilde counit. The sheaf epimorphism is
retained throughout.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory QuotientPair
universe u
variable (A : CommRingCat.{u}) {n : ℕ} {M : (Spec A).Modules} [M.IsQuasicoherent]
  (q : coordinateFreeSheaf (Spec A) n ⟶ M) [Epi q]

/-- The quotient-module equivalence carries the kernel quotient map to the coordinate quotient
map. -/
theorem affineCoordinateQuotientEquiv_source :
    (affineCoordinateQuotientEquiv A q).toLinearMap.comp
      (LinearMap.ker (affineCoordinateQuotientMap A q)).mkQ =
    affineCoordinateQuotientMap A q := by
  apply LinearMap.ext
  intro x
  exact LinearMap.quotKerEquivOfSurjective_apply_mk (affineCoordinateQuotientMap A q)
    (affineCoordinateQuotientMap_surjective A q) x

/-- The sheaf is the associated sheaf of its original coordinate-kernel quotient. -/
def affineCoordinateQuotientSheafIso :
    tilde (ModuleCat.of A
      ((Fin n → A) ⧸ LinearMap.ker (affineCoordinateQuotientMap A q))) ≅ M := by
  let e : tilde (sheafGlobalModule M) ≅ M :=
    @asIso ((Spec A).Modules) _ _ _ M.fromTildeΓ
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := A) M)
  exact (tilde.functor A).mapIso (affineCoordinateQuotientEquiv A q).toModuleIso ≪≫ e

/-- The quotient-sheaf comparison recovers the given coordinate sheaf quotient. -/
@[reassoc]
theorem affineCoordinateQuotientSheafIso_source :
    (coordinateTildeFreeIso A n).inv ≫
      tilde.map (ModuleCat.ofHom (LinearMap.ker (affineCoordinateQuotientMap A q)).mkQ) ≫
      (affineCoordinateQuotientSheafIso A q).hom = q := by
  let Q : ModuleCat A := ModuleCat.of A
    ((Fin n → A) ⧸ LinearMap.ker (affineCoordinateQuotientMap A q))
  let s : ModuleCat.of A (Fin n → A) ⟶ Q :=
    ModuleCat.ofHom (LinearMap.ker (affineCoordinateQuotientMap A q)).mkQ
  let e : Q ⟶ sheafGlobalModule M :=
    (affineCoordinateQuotientEquiv A q).toModuleIso.hom
  let c : (tilde.functor A).obj (sheafGlobalModule M) ⟶ M := M.fromTildeΓ
  let f : (tilde.functor A).obj (ModuleCat.of A (Fin n → A)) ≅
      coordinateFreeSheaf (Spec A) n := coordinateTildeFreeIso A n
  have hse : s ≫ e = ModuleCat.ofHom (affineCoordinateQuotientMap A q) :=
    congrArg (fun k => ModuleCat.ofHom k) (affineCoordinateQuotientEquiv_source A q)
  have hm : (tilde.functor A).map s ≫ (tilde.functor A).map e =
      (tilde.functor A).map (ModuleCat.ofHom (affineCoordinateQuotientMap A q)) :=
    ((tilde.functor A).map_comp s e).symm.trans
      (congrArg (fun k => (tilde.functor A).map k) hse)
  have hs : (tilde.functor A).map (ModuleCat.ofHom (affineCoordinateQuotientMap A q)) ≫ c =
      f.hom ≫ q := affineCoordinateQuotientMap_source A q
  change f.inv ≫ ((tilde.functor A).map s ≫ (tilde.functor A).map e ≫ c) = q
  calc
    _ = f.inv ≫ (((tilde.functor A).map s ≫ (tilde.functor A).map e) ≫ c) :=
      congrArg (fun k => f.inv ≫ k) (Category.assoc _ _ _).symm
    _ = f.inv ≫ ((tilde.functor A).map
        (ModuleCat.ofHom (affineCoordinateQuotientMap A q)) ≫ c) :=
      congrArg (fun k => f.inv ≫ (k ≫ c)) hm
    _ = f.inv ≫ (f.hom ≫ q) := congrArg (fun k => f.inv ≫ k) hs
    _ = q := f.inv_hom_id_assoc q

variable (d : ℕ) [Module.Finite A (sheafGlobalModule M)]
  [Module.Projective A (sheafGlobalModule M)]
  (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (sheafGlobalModule M) p = d)

/-- A finite-projective affine quotient sheaf has its Grassmannian
presentation, with precisely the original labelled source map. -/
def affineCoordinateGrassmannianSheafIso :
    coordinateQuotientSheaf A (affineCoordinateGrassmannian A q d hrank) ≅ M :=
  affineCoordinateQuotientSheafIso A q

/-- The Grassmannian sheaf comparison identifies its universal quotient with the given quotient. -/
@[reassoc]
theorem AffineCoordinate.grassmannianSheafIso_source :
    coordinateQuotientSheafMap A (affineCoordinateGrassmannian A q d hrank) ≫
      (affineCoordinateGrassmannianSheafIso A q d hrank).hom = q :=
  affineCoordinateQuotientSheafIso_source A q

end FlagVarieties.Foundations.QuotientCharts
