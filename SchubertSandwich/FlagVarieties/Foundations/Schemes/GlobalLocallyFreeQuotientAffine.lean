import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineUniversalClassification
import SchubertSandwich.FlagVarieties.Foundations.Schemes.CoordinateLocalFramesPullback

/-!
# Local classifying maps on every incoming affine scheme

The structural map to the coefficient spectrum determines the algebra structure.
The quotient and its local frames pull back from the given scheme.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory ModuleSheafGluing
universe u
variable (R : Type u) [CommRing R] {X : Scheme.{u}} {n : ℕ} {M : X.Modules}
  (b : X ⟶ Spec (CommRingCat.of R))
  (q : coordinateFreeSheaf X n ⟶ M) [Epi q] (d : ℕ)
  (hfree : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (M.over U ≅
      SheafOfModules.free (R := X.ringCatSheaf.over U) (CoordinateIndex.{u} d)))
  (A : CommRingCat.{u}) (h : Spec A ⟶ X)

/-- Classifying morphism of the pullback quotient on any affine source. -/
def locallyFreeQuotientAffineMorphism : Spec A ⟶ selectedChartScheme R n d := by
  letI : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  exact affineLocallyFreeQuotientMorphism R A (coordinatePullbackQuotient h q) d
    (coordinateLocalFrames_pullback h M d hfree)

/-- The affine classifying morphism lies over the restricted base morphism. -/
@[reassoc]
theorem locallyFreeQuotientAffineMorphism_toSpec :
    locallyFreeQuotientAffineMorphism R b q d hfree A h ≫
      selectedChartSchemeToSpec R n d = h ≫ b := by
  let : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  unfold locallyFreeQuotientAffineMorphism
  rw [affineLocallyFreeQuotientMorphism_toSpec]
  exact Spec.map_preimage_unop (h ≫ b)

/-- Universal quotient recovery retains the original pulled-back target. -/
def locallyFreeQuotientAffineIso :
    (Scheme.Modules.pullback (locallyFreeQuotientAffineMorphism R b q d hfree A h)).obj
        (selectedUniversalQuotientSheaf R n d) ≅
      (Scheme.Modules.pullback h).obj M := by
  letI : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  exact affineLocallyFreeUniversalQuotientIso R A (coordinatePullbackQuotient h q) d
    (coordinateLocalFrames_pullback h M d hfree)

/--
The affine universal target isomorphism identifies the pulled-back universal quotient with the
given local quotient.
-/
@[reassoc]
theorem locallyFreeQuotientAffineIso_source :
    coordinatePullbackQuotient (locallyFreeQuotientAffineMorphism R b q d hfree A h)
        (selectedUniversalQuotient R n d) ≫
      (locallyFreeQuotientAffineIso R b q d hfree A h).hom =
      coordinatePullbackQuotient h q := by
  let : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  exact AffineLocallyFree.universalQuotientIso_source R A (coordinatePullbackQuotient h q) d
    (coordinateLocalFrames_pullback h M d hfree)

end FlagVarieties.Foundations.QuotientCharts
