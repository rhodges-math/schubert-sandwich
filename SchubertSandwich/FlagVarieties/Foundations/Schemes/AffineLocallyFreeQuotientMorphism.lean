import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateSheafClassification
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedQuotientMorphism

/-!
# The classifying morphism of an affine locally free quotient

The input is an epimorphism of module sheaves with locally trivial
rank-d target. Its original coordinate kernel defines a morphism to the
glued Grassmannian chart scheme. Source-preserving isomorphisms of
the target leave this morphism unchanged.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] (A : CommRingCat.{u}) [Algebra R A]
  {n : ℕ} {M : (Spec A).Modules}
  (q : coordinateFreeSheaf (Spec A) n ⟶ M) [Epi q] (d : ℕ)
  (hfree : ∀ p : Spec A, ∃ U : (Spec A).Opens, p ∈ U ∧
    Nonempty (M.over U ≅
      SheafOfModules.free (R := (Spec A).ringCatSheaf.over U) (CoordinateIndex.{u} d)))

/-- The affine classifying morphism obtained from the original quotient kernel. -/
def affineLocallyFreeQuotientMorphism : Spec A ⟶ selectedChartScheme R n d :=
  selectedQuotientMorphism R (affineLocallyFreeGrassmannian A q d hfree)

/-- The classifying morphism of a locally free quotient preserves its affine structure map. -/
@[reassoc]
theorem affineLocallyFreeQuotientMorphism_toSpec :
    affineLocallyFreeQuotientMorphism R A q d hfree ≫ selectedChartSchemeToSpec R n d =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
  selectedQuotientMorphism_toSpec


end FlagVarieties.Foundations.QuotientCharts
