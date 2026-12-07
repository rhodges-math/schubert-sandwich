import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateQuotientCoverDescent
import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateQuotientSourceMap

/-!
# Comparing the two affine quotient sheaves on the derived cover

The universal quotient pulled back along the intrinsic quotient morphism
and the associated sheaf of the original module quotient have
source-preserving isomorphic pullbacks on the derived presentation cover.
Descent then identifies the quotient sheaves globally, preserving
the original labelled source. No global basis or presentation cover is
part of the input, and the result is independent of the derived cover.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {n d : ℕ} {P : Module.Grassmannian A (Fin n → A) d}

/-- Both quotient sheaves are compared on each original localization domain. -/
def SelectedQuotientCover.associatedPullbackIso (D : SelectedQuotientCover R A P)
    (i : D.index) :
    (Scheme.Modules.pullback (D.schemeCover.f i)).obj (selectedUniversalAffinePullback R A P) ≅
      (Scheme.Modules.pullback (D.schemeCover.f i)).obj
        (coordinateQuotientSheaf (CommRingCat.of A) P) :=
  D.universalPullbackIso i ≪≫
    (coordinateQuotientSheafPullbackIso A (Localization.Away (D.element i)) P).symm

/-- The cover's pulled-back quotient comparison preserves the coordinate quotient map. -/
@[reassoc]
theorem SelectedQuotientCover.associatedPullbackIso_source
    (D : SelectedQuotientCover R A P) (i : D.index) :
    coordinatePullbackQuotient (D.schemeCover.f i)
        (selectedUniversalAffinePullbackQuotient R A P) ≫
      (D.associatedPullbackIso i).hom =
    coordinatePullbackQuotient (D.schemeCover.f i)
      (coordinateQuotientSheafMap (CommRingCat.of A) P) := by
  let X : Scheme.{u} := Spec (CommRingCat.of (Localization.Away (D.element i)))
  let f : X ⟶ Spec (CommRingCat.of A) := D.schemeCover.f i
  let F : (Spec (CommRingCat.of A)).Modules ⥤ X.Modules := Scheme.Modules.pullback f
  let Q : X.Modules := coordinateQuotientSheaf
    (CommRingCat.of (Localization.Away (D.element i)))
      (coordinateGrassmannianBaseChange (Localization.Away (D.element i)) P)
  let e : F.obj (selectedUniversalAffinePullback R A P) ≅ Q := D.universalPullbackIso i
  let c : F.obj (coordinateQuotientSheaf (CommRingCat.of A) P) ≅ Q :=
    coordinateQuotientSheafPullbackIso A (Localization.Away (D.element i)) P
  let qU : coordinateFreeSheaf X n ⟶ F.obj (selectedUniversalAffinePullback R A P) :=
    coordinatePullbackQuotient f (selectedUniversalAffinePullbackQuotient R A P)
  let qC : coordinateFreeSheaf X n ⟶ F.obj (coordinateQuotientSheaf (CommRingCat.of A) P) :=
    coordinatePullbackQuotient f (coordinateQuotientSheafMap (CommRingCat.of A) P)
  let qB : coordinateFreeSheaf X n ⟶ Q := coordinateQuotientSheafMap
    (CommRingCat.of (Localization.Away (D.element i)))
      (coordinateGrassmannianBaseChange (Localization.Away (D.element i)) P)
  have hu : qU ≫ e.hom = qB := D.universalPullbackIso_source i
  have hc : qC ≫ c.hom = qB :=
    CoordinateQuotient.sheafPullbackIso_coordinate_source A (Localization.Away (D.element i)) P
  have hpost := congrArg (fun k : coordinateFreeSheaf X n ⟶ Q => k ≫ c.inv) (hu.trans hc.symm)
  have hr : (qC ≫ c.hom) ≫ c.inv = qC :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun k => qC ≫ k) c.hom_inv_id).trans (Category.comp_id _))
  change qU ≫ (e.hom ≫ c.inv) = qC
  exact (Category.assoc _ _ _).symm.trans (hpost.trans hr)

/-- Descend the source-preserving comparisons over any derived presentation cover. -/
def SelectedQuotientCover.associatedQuotientIso (D : SelectedQuotientCover R A P) :
    selectedUniversalAffinePullback R A P ≅ coordinateQuotientSheaf (CommRingCat.of A) P :=
  coordinateQuotientIsoOfCover D.schemeCover
    (selectedUniversalAffinePullbackQuotient R A P)
    (coordinateQuotientSheafMap (CommRingCat.of A) P)
    D.associatedPullbackIso D.associatedPullbackIso_source

/-- The glued associated quotient comparison preserves the coordinate quotient map. -/
@[reassoc]
theorem SelectedQuotientCover.associatedQuotientIso_source (D : SelectedQuotientCover R A P) :
    selectedUniversalAffinePullbackQuotient R A P ≫ D.associatedQuotientIso.hom =
      coordinateQuotientSheafMap (CommRingCat.of A) P :=
  coordinateQuotientIsoOfCover_source D.schemeCover
    (selectedUniversalAffinePullbackQuotient R A P)
    (coordinateQuotientSheafMap (CommRingCat.of A) P)
    D.associatedPullbackIso D.associatedPullbackIso_source

variable (R A P)

/-- Pulling back the universal quotient along a quotient's intrinsic
classifying map recovers its associated quotient sheaf. -/
def selectedUniversalAffineQuotientIso :
    selectedUniversalAffinePullback R A P ≅ coordinateQuotientSheaf (CommRingCat.of A) P :=
  (selectedQuotientCover R A P).associatedQuotientIso

/-- The universal affine quotient comparison identifies its quotient source with the prescribed
one. -/
@[reassoc]
theorem SelectedUniversal.affineQuotientIso_source :
    selectedUniversalAffinePullbackQuotient R A P ≫
      (selectedUniversalAffineQuotientIso R A P).hom =
    coordinateQuotientSheafMap (CommRingCat.of A) P :=
  (selectedQuotientCover R A P).associatedQuotientIso_source


end FlagVarieties.Foundations.QuotientCharts
