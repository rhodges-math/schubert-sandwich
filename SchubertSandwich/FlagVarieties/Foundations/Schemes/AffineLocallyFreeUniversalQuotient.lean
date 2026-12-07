import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineLocallyFreeQuotientMorphism
import SchubertSandwich.FlagVarieties.Foundations.Schemes.UniversalAffineQuotientComparison

/-!
# The universal quotient recovers every affine locally free quotient

The classifying morphism was constructed from the original coordinate
kernel. Its pullback of the universal sheaf is identified with
the given sheaf, preserving the original labelled quotient map. The
source equation makes this isomorphism unique.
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

/-- Pullback of the universal target is the original quotient sheaf. -/
def affineLocallyFreeUniversalQuotientIso :
    (Scheme.Modules.pullback (affineLocallyFreeQuotientMorphism R A q d hfree)).obj
      (selectedUniversalQuotientSheaf R n d) ≅ M :=
  selectedUniversalAffineQuotientIso R A (affineLocallyFreeGrassmannian A q d hfree) ≪≫
    affineLocallyFreeGrassmannianSheafIso A q d hfree

/-- The universal quotient comparison carries the pulled-back universal map to the given
quotient. -/
@[reassoc]
theorem AffineLocallyFree.universalQuotientIso_source :
    coordinatePullbackQuotient (affineLocallyFreeQuotientMorphism R A q d hfree)
        (selectedUniversalQuotient R n d) ≫
      (affineLocallyFreeUniversalQuotientIso R A q d hfree).hom = q := by
  change selectedUniversalAffinePullbackQuotient R A
      (affineLocallyFreeGrassmannian A q d hfree) ≫
    ((selectedUniversalAffineQuotientIso R A
      (affineLocallyFreeGrassmannian A q d hfree)).hom ≫
      (affineLocallyFreeGrassmannianSheafIso A q d hfree).hom) = q
  rw [← Category.assoc, SelectedUniversal.affineQuotientIso_source]
  exact AffineLocallyFree.grassmannianSheafIso_source A q d hfree


end FlagVarieties.Foundations.QuotientCharts
