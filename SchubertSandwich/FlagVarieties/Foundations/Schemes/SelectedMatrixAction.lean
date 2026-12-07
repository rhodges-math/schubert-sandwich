import SchubertSandwich.FlagVarieties.Foundations.Schemes.GlobalLocallyFreeQuotient
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedFlagMatrixActionNaturality

/-!
The constant matrix morphism of the quotient Grassmannian. Its
universal quotient is precomposed by the inverse matrix, so its kernel
transforms by the matrix itself. The source maps and arbitrary scheme
pullbacks are retained. The varying universal matrix is
`Schemes/GeneralLinearGrassmannian.lean`, with its group-action laws in
`Schemes/GeneralLinearGrassmannianLawsAffine.lean` and
`Schemes/GeneralLinearGrassmannianLawsGroup.lean`.
-/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory ModuleSheafGluing
universe u
variable (R : Type u) [CommRing R] {n : ℕ} (d : ℕ)
  (L : Matrix (Fin n) (Fin n) R) (hL : IsUnit L)

/-- The morphism classifying the transported original universal quotient. -/
def selectedMatrixAction : selectedChartScheme R n d ⟶ selectedChartScheme R n d :=
  globalLocallyFreeQuotientMorphism R (selectedChartSchemeToSpec R n d)
    ((constantMatrixSheafIso R (selectedChartSchemeToSpec R n d) L hL).inv ≫
      selectedUniversalQuotient R n d) d
    (selectedUniversalQuotient_over_frames R n d)

/-- The selected Grassmannian matrix action preserves the base structure map. -/
@[reassoc] theorem selectedMatrixAction_toSpec :
    selectedMatrixAction R d L hL ≫ selectedChartSchemeToSpec R n d =
      selectedChartSchemeToSpec R n d :=
  globalLocallyFreeQuotientMorphism_toSpec R _ _ _ _

/-- The transformed universal target is the original quotient target. -/
def selectedMatrixActionTargetIso :
    (Scheme.Modules.pullback (selectedMatrixAction R d L hL)).obj
      (selectedUniversalQuotientSheaf R n d) ≅ selectedUniversalQuotientSheaf R n d :=
  globalLocallyFreeUniversalIso R _ _ _ _

/-- The matrix action comparison identifies the pulled-back quotient with inverse matrix
transport. -/
@[reassoc] theorem selectedMatrixActionTargetIso_source :
    coordinatePullbackQuotient (selectedMatrixAction R d L hL)
      (selectedUniversalQuotient R n d) ≫
        (selectedMatrixActionTargetIso R d L hL).hom =
      (constantMatrixSheafIso R (selectedChartSchemeToSpec R n d) L hL).inv ≫
        selectedUniversalQuotient R n d :=
  globalLocallyFreeUniversalIso_source R _ _ _ _


end FlagVarieties.Foundations.QuotientCharts
