import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedMatrixAction
import SchubertSandwich.FlagVarieties.Foundations.Schemes.ConstantMatrixSheafAffine
import SchubertSandwich.FlagVarieties.Foundations.Schemes.ConstantMatrixAffineQuotient
import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineCoordinateSheafRecovery
import SchubertSandwich.FlagVarieties.Foundations.Flags.GrassmannianTransport
import SchubertSandwich.FlagVarieties.Foundations.Flags.ProjectiveGrassmannian
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedAffineClassification
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The general-linear action on quotient Grassmannians

The universal invertible matrix transports the universal quotient over `GLₙ ×_R Gr_d(Rⁿ)`.
Its classifying morphism defines the general-linear action and preserves the coefficient base.
-/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ModuleSheafGluing
universe u
variable (R : Type u) [CommRing R] (n d : ℕ)

/-- The product `GLₙ ×_R Gr` of `GLₙ` and the Grassmannian `Gr` of rank-`d` quotients of `𝒪ⁿ`. -/
def generalLinearGrassmannianProduct : Scheme.{u} :=
  pullback (TauCeti.GeneralLinear.groupScheme R n).X.hom
    (selectedChartSchemeToSpec R n d)

/-- The projection `GLₙ ×_R Gr ⟶ GLₙ`. -/
def generalLinearGrassmannianGroup : generalLinearGrassmannianProduct R n d ⟶
    (TauCeti.GeneralLinear.groupScheme R n).X.left :=
  pullback.fst _ _

/-- The projection `GLₙ ×_R Gr ⟶ Gr`. -/
def generalLinearGrassmannianPoint : generalLinearGrassmannianProduct R n d ⟶
    selectedChartScheme R n d :=
  pullback.snd _ _

/-- The structure morphism `GLₙ ×_R Gr ⟶ Spec R`. -/
def generalLinearGrassmannianToSpec : generalLinearGrassmannianProduct R n d ⟶
    Spec (CommRingCat.of R) :=
  generalLinearGrassmannianPoint R n d ≫ selectedChartSchemeToSpec R n d

/-- The projection to `GLₙ`, followed by `GLₙ ≅ Spec 𝒪(GLₙ)`. -/
def generalLinearGrassmannianCoordinateMap : generalLinearGrassmannianProduct R n d ⟶
    Spec (CommRingCat.of (TauCeti.GeneralLinear.CoordinateRing R n)) :=
  generalLinearGrassmannianGroup R n d ≫
    (TauCeti.GeneralLinear.groupSchemeSpecIso R n).hom

/-- The generic invertible matrix over `𝒪(GLₙ)`. -/
def generalLinearGrassmannianMatrix :
    Matrix (Fin n) (Fin n) (TauCeti.GeneralLinear.CoordinateRing R n) :=
  TauCeti.GeneralLinear.localizedGenericMatrix R n

/-- The universal matrix on the general-linear Grassmannian product is invertible. -/
theorem generalLinearGrassmannianMatrix_isUnit :
    IsUnit (generalLinearGrassmannianMatrix R n) := by
  exact (Matrix.isUnit_iff_isUnit_det (generalLinearGrassmannianMatrix R n)).mpr
    (TauCeti.GeneralLinear.isUnit_det_localizedGenericMatrix R n)

/-- The quotient of `𝒪ⁿ` on `GLₙ ×_R Gr`: the pulled-back universal quotient, precomposed with the
automorphism of `𝒪ⁿ` given by the generic matrix. -/
def generalLinearGrassmannianQuotient :
    coordinateFreeSheaf (generalLinearGrassmannianProduct R n d) n ⟶
      (Scheme.Modules.pullback (generalLinearGrassmannianPoint R n d)).obj
        (selectedUniversalQuotientSheaf R n d) :=
  (constantMatrixSheafIso (TauCeti.GeneralLinear.CoordinateRing R n)
    (generalLinearGrassmannianCoordinateMap R n d)
    (generalLinearGrassmannianMatrix R n)
    (generalLinearGrassmannianMatrix_isUnit R n)).inv ≫
      coordinatePullbackQuotient (generalLinearGrassmannianPoint R n d)
        (selectedUniversalQuotient R n d)

/-- The matrix-transported universal Grassmannian quotient is an epimorphism. -/
instance generalLinearGrassmannianQuotient_epi :
    Epi (generalLinearGrassmannianQuotient R n d) := by
  unfold generalLinearGrassmannianQuotient
  infer_instance

/-- The action `GLₙ ×_R Gr ⟶ Gr`: the classifying morphism of `generalLinearGrassmannianQuotient`.
-/
def generalLinearGrassmannianAction :
    generalLinearGrassmannianProduct R n d ⟶ selectedChartScheme R n d :=
  globalLocallyFreeQuotientMorphism R (generalLinearGrassmannianToSpec R n d)
    (generalLinearGrassmannianQuotient R n d) d
    (coordinateLocalFrames_pullback (generalLinearGrassmannianPoint R n d)
      (selectedUniversalQuotientSheaf R n d) d
      (selectedUniversalQuotient_over_frames R n d))

/-- The general-linear Grassmannian action preserves its structure morphism to the coefficient
base. -/
@[reassoc] theorem generalLinearGrassmannianAction_toSpec :
    generalLinearGrassmannianAction R n d ≫ selectedChartSchemeToSpec R n d =
      generalLinearGrassmannianToSpec R n d :=
  globalLocallyFreeQuotientMorphism_toSpec R _ _ _ _

/-- The pullback of the universal quotient along the action is the target of
`generalLinearGrassmannianQuotient`. -/
def generalLinearGrassmannianActionTargetIso :
    (Scheme.Modules.pullback (generalLinearGrassmannianAction R n d)).obj
      (selectedUniversalQuotientSheaf R n d) ≅
    (Scheme.Modules.pullback (generalLinearGrassmannianPoint R n d)).obj
      (selectedUniversalQuotientSheaf R n d) :=
  globalLocallyFreeUniversalIso R _ _ _ _

/-- The Grassmannian action target comparison preserves the transported universal quotient map. -/
@[reassoc] theorem GeneralLinearGrassmannian.actionTargetIso_source :
    coordinatePullbackQuotient (generalLinearGrassmannianAction R n d)
      (selectedUniversalQuotient R n d) ≫
        (generalLinearGrassmannianActionTargetIso R n d).hom =
      generalLinearGrassmannianQuotient R n d :=
  globalLocallyFreeUniversalIso_source R _ _ _ _


end FlagVarieties.Foundations.QuotientCharts
