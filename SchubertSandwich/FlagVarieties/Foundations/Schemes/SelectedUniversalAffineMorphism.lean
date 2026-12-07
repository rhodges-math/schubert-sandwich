import SchubertSandwich.FlagVarieties.Foundations.Schemes.UniversalAffineQuotientComparison
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedAffineClassification

/-!
# The universal quotient on every incoming affine morphism

The earlier affine morphism classification recovers a coordinate kernel
from an arbitrary morphism over the coefficient base. The pullback
of the universal sheaf is its associated quotient, with the original
labelled source preserved.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {n d : ℕ}
  (F : Spec (CommRingCat.of A) ⟶ selectedChartScheme R n d)
  (hF : F ≫ selectedChartSchemeToSpec R n d =
    Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The universal pullback is the quotient recovered from the morphism. -/
def selectedUniversalAffineMorphismIso :
    (Scheme.Modules.pullback F).obj (selectedUniversalQuotientSheaf R n d) ≅
      coordinateQuotientSheaf (CommRingCat.of A) (quotientOfSelectedMorphism F hF) :=
  (Scheme.Modules.pullbackCongr
    (SelectedQuotientMorphism.quotientOfSelectedMorphism F hF).symm).app
      (selectedUniversalQuotientSheaf R n d) ≪≫
    selectedUniversalAffineQuotientIso R A (quotientOfSelectedMorphism F hF)

/-- The affine morphism comparison identifies its universal quotient with the recovered
quotient sheaf. -/
@[reassoc]
theorem SelectedUniversal.affineMorphismIso_source :
    coordinatePullbackQuotient F (selectedUniversalQuotient R n d) ≫
      (selectedUniversalAffineMorphismIso F hF).hom =
    coordinateQuotientSheafMap (CommRingCat.of A) (quotientOfSelectedMorphism F hF) := by
  unfold selectedUniversalAffineMorphismIso
  simp only [Iso.trans_hom, Iso.app_hom]
  rw [← Category.assoc, coordinatePullbackQuotient_congr]
  exact SelectedUniversal.affineQuotientIso_source R A (quotientOfSelectedMorphism F hF)

end FlagVarieties.Foundations.QuotientCharts
