import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateSheafGenerators
import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientLineSheafPullback

/-!
# Pullback of scalar maps and labelled free sheaves

Scalar multiplication on the unit sheaf is induced by the associated
sheaf functor. Its pullback compatibility uses the structure-sheaf map
of `Spec.map` and the sheaf pullback adjunction.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- Multiplication on the original scalar module. -/
def scalarLinear (A : CommRingCat.{u}) (r : A) : A →ₗ[A] A :=
  (LinearMap.id : A →ₗ[A] A).smulRight r

/-- The associated scalar endomorphism of the unit sheaf. -/
def affineScalarSheafMap (A : CommRingCat.{u}) (r : A) :
    QuotientPair.unitSheaf (Spec A) ⟶ QuotientPair.unitSheaf (Spec A) :=
  tilde.map (ModuleCat.ofHom (scalarLinear A r))

/-- On every open, the associated scalar map multiplies by the section of the structure sheaf. -/
theorem affineScalarSheafMap_app (A : CommRingCat.{u}) (r : A)
    (U : (Spec A).Opens) (x : Γ(Spec A, U)) :
    (affineScalarSheafMap A r).app U x = x * algebraMap A Γ(Spec A, U) r := by
  have h := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (ModuleCat.ofHom (scalarLinear A r)) U) (1 : A)
  have h1 : (tilde.toOpen (ModuleCat.of A A) U) (1 : A) = (1 : Γ(Spec A, U)) := by
    change (algebraMap A Γ(Spec A, U)) 1 = 1
    exact map_one _
  change (affineScalarSheafMap A r).app U
      ((tilde.toOpen (ModuleCat.of A A) U) 1) =
    (tilde.toOpen (ModuleCat.of A A) U) (scalarLinear A r 1) at h
  rw [h1] at h
  have hr' : (tilde.toOpen (ModuleCat.of A A) U) r = algebraMap A Γ(Spec A, U) r := rfl
  have hr : (affineScalarSheafMap A r).app U (1 : Γ(Spec A, U)) =
      algebraMap A Γ(Spec A, U) r := by
    simpa only [scalarLinear, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, hr']
      using h
  rw [QuotientPair.unitSheaf_hom_apply, hr]
  rfl

/-- Canonical pullback identification retaining every original coordinate label. -/
def coordinatePullbackIso {X Y : Scheme.{u}} (f : Y ⟶ X) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (coordinateFreeSheaf X n) ≅ coordinateFreeSheaf Y n := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (CoordinateIndex.{u} n)

/-- The coordinate pullback isomorphism preserves each labelled free-sheaf generator. -/
@[reassoc (attr := simp)]
theorem coordinatePullbackIso_generator {X Y : Scheme.{u}} (f : Y ⟶ X)
    {n : ℕ} (i : CoordinateIndex.{u} n) :
    (Scheme.Modules.pullback f).map (SheafOfModules.ιFree i) ≫
      (coordinatePullbackIso f n).hom =
    (QuotientPair.quotientPullbackUnitIso f).hom ≫ SheafOfModules.ιFree i := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom i

variable {A B : CommRingCat.{u}} (k : A ⟶ B)

/-- The structure-sheaf map transports a coefficient along the original
ring homomorphism on every inverse-image open. -/
theorem specMap_app_algebraMap (U : (Spec A).Opens) (r : A) :
    (Spec.map k).app U (algebraMap A Γ(Spec A, U) r) =
      algebraMap B Γ(Spec B, (Spec.map k) ⁻¹ᵁ U) (k r) :=
  StructureSheaf.toOpen_comp_comap_apply k.hom U r

/-- Scalar maps commute with the canonical unit-to-pushforward map. -/
theorem affineScalarSheafMap_pushforward (r : A) :
    affineScalarSheafMap A r ≫
      SheafOfModules.unitToPushforwardObjUnit (Spec.map k).toRingCatSheafHom =
    SheafOfModules.unitToPushforwardObjUnit (Spec.map k).toRingCatSheafHom ≫
      (Scheme.Modules.pushforward (Spec.map k)).map (affineScalarSheafMap B (k r)) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change (Spec.map k).app U ((affineScalarSheafMap A r).app U x) =
    (affineScalarSheafMap B (k r)).app ((Spec.map k) ⁻¹ᵁ U) ((Spec.map k).app U x)
  let V : (Spec B).Opens := (Spec.map k) ⁻¹ᵁ U
  let cA : Γ(Spec A, U) → Γ(Spec A, U) := (affineScalarSheafMap A r).app U
  let cB : Γ(Spec B, V) → Γ(Spec B, V) := (affineScalarSheafMap B (k r)).app V
  let φ : Γ(Spec A, U) →+* Γ(Spec B, V) := ((Spec.map k).app U).hom
  let x' : Γ(Spec A, U) := x
  have ha : cA x' = x' * algebraMap A Γ(Spec A, U) r :=
    affineScalarSheafMap_app A r U x'
  have hb : cB (φ x') = φ x' * algebraMap B Γ(Spec B, V) (k r) :=
    affineScalarSheafMap_app B (k r) V (φ x')
  exact (congrArg φ ha).trans
    ((φ.map_mul _ _).trans
      ((congrArg (fun y => φ x' * y) (specMap_app_algebraMap k U r)).trans hb.symm))

/-- Geometric pullback of scalar multiplication, under the canonical
unit-sheaf comparison; no property of the ring homomorphism is required. -/
@[reassoc]
theorem affineScalarSheafMap_pullback (r : A) :
    (Scheme.Modules.pullback (Spec.map k)).map (affineScalarSheafMap A r) ≫
      (QuotientPair.quotientPullbackUnitIso (Spec.map k)).hom =
    (QuotientPair.quotientPullbackUnitIso (Spec.map k)).hom ≫
      affineScalarSheafMap B (k r) := by
  let : (SheafOfModules.pushforward (Spec.map k).toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map k)).isRightAdjoint
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map k)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have hu : ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map k)).homEquiv _ _)
      (QuotientPair.quotientPullbackUnitIso (Spec.map k)).hom =
      SheafOfModules.unitToPushforwardObjUnit (Spec.map k).toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (Spec.map k).toRingCatSheafHom
  rw [hu]
  exact affineScalarSheafMap_pushforward k r

end FlagVarieties.Foundations.QuotientCharts
