import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateQuotientSheafChange

/-!
# The original quotient source under affine sheaf pullback

The comparison of associated quotient sheaves is paired with the
corresponding comparison of the ambient coordinate module sheaves. Their
square preserves the original quotient map `P.toSubmodule.mkQ`.
The further identification with the canonical labelled free-sheaf pullback
isomorphism is `Schemes/CoordinateQuotientNormalization.lean`.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory

universe u

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
  {n d : ℕ} (P : Module.Grassmannian R (Fin n → R) d)

/-- Associated-sheaf pullback comparison on the original ambient
finite-coordinate module. -/
def coordinateTildeFreePullbackIso :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).obj
        (tilde (ModuleCat.of R (Fin n → R))) ≅
      tilde (ModuleCat.of B (Fin n → B)) :=
  AffineTildePullback.baseChangeIso (CommRingCat.ofHom (algebraMap R B))
      (ModuleCat.of R (Fin n → R)) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (coordinateExtendedFreeIso R B (n := n))

/-- The sheaf quotient square retains the original ambient quotient
map under arbitrary scalar extension. -/
theorem CoordinateQuotient.sheafPullbackIso_source :
    (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))).map
        (tilde.map (ModuleCat.ofHom P.toSubmodule.mkQ)) ≫
      (coordinateQuotientSheafPullbackIso R B P).hom =
    (coordinateTildeFreePullbackIso R B (n := n)).hom ≫
      tilde.map (ModuleCat.ofHom
        (coordinateGrassmannianBaseChange B P).toSubmodule.mkQ) := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  let F := Scheme.Modules.pullback (Spec.map φ)
  let E : ModuleCat R ⥤ ModuleCat B := ModuleCat.extendScalars (algebraMap R B)
  let T : ModuleCat B ⥤ (Spec (CommRingCat.of B)).Modules := tilde.functor (CommRingCat.of B)
  let M := ModuleCat.of R (Fin n → R)
  let N := ModuleCat.of R ((Fin n → R) ⧸ P.toSubmodule)
  let M' := ModuleCat.of B (Fin n → B)
  let N' := ModuleCat.of B ((Fin n → B) ⧸ (coordinateGrassmannianBaseChange B P).toSubmodule)
  let q : M ⟶ N := ModuleCat.ofHom P.toSubmodule.mkQ
  let q' : M' ⟶ N' := ModuleCat.ofHom (coordinateGrassmannianBaseChange B P).toSubmodule.mkQ
  let em : E.obj M ≅ M' := coordinateExtendedFreeIso R B (n := n)
  let en : E.obj N ≅ N' := coordinateExtendedQuotientIso R B P
  let bm : F.obj (tilde M) ≅ T.obj (E.obj M) := AffineTildePullback.baseChangeIso φ M
  let bn : F.obj (tilde N) ≅ T.obj (E.obj N) := AffineTildePullback.baseChangeIso φ N
  have hn : F.map (tilde.map q) ≫ bn.hom = bm.hom ≫ T.map (E.map q) :=
    AffineTildePullback.baseChangeIso_map φ q
  have hq : E.map q ≫ en.hom = em.hom ≫ q' := coordinateExtendedQuotientIso_source R B P
  have hm : T.map (E.map q) ≫ T.map en.hom = T.map em.hom ≫ T.map q' :=
    (T.map_comp _ _).symm.trans
      ((congrArg (fun k => T.map k) hq).trans (T.map_comp _ _))
  change F.map (tilde.map q) ≫ (bn.hom ≫ T.map en.hom) =
    (bm.hom ≫ T.map em.hom) ≫ T.map q'
  calc
    F.map (tilde.map q) ≫ (bn.hom ≫ T.map en.hom) =
        (F.map (tilde.map q) ≫ bn.hom) ≫ T.map en.hom := (Category.assoc _ _ _).symm
    _ = (bm.hom ≫ T.map (E.map q)) ≫ T.map en.hom :=
      congrArg (fun k => k ≫ T.map en.hom) hn
    _ = bm.hom ≫ (T.map (E.map q) ≫ T.map en.hom) := Category.assoc _ _ _
    _ = bm.hom ≫ (T.map em.hom ≫ T.map q') := congrArg (fun k => bm.hom ≫ k) hm
    _ = (bm.hom ≫ T.map em.hom) ≫ T.map q' := (Category.assoc _ _ _).symm

end FlagVarieties.Foundations.QuotientCharts
