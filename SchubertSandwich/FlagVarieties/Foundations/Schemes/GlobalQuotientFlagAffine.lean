import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineQuotientFlagClassification

/-!
# Local classifying maps of flags on arbitrary scheme bases

An affine morphism to the base pulls back the quotient-sheaf flag.
The map to Spec R determines its scalar structure, its local classifying
morphism, and the comparisons of quotient targets.
-/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] {X : Scheme.{u}} {n : ℕ}
  (b : X ⟶ Spec (CommRingCat.of R)) (F : QuotientFlagFamily X n)
  (A : CommRingCat.{u}) (h : Spec A ⟶ X)

/-- For an affine scheme `Spec A ⟶ X`, the morphism `Spec A ⟶ Flₙ` classifying the pullback of the
quotient flag family `F`. -/
def quotientFlagAffineMorphism : Spec A ⟶ selectedFlagChartScheme R n := by
  letI : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  exact affineQuotientFlagMorphism R A (F.pullback h)

/-- The affine flag classifying morphism lies over the restricted base morphism. -/
@[reassoc]
theorem quotientFlagAffineMorphism_toSpec :
    quotientFlagAffineMorphism R b F A h ≫ selectedFlagChartSchemeToSpec R n = h ≫ b := by
  let : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  unfold quotientFlagAffineMorphism
  rw [affineQuotientFlagMorphism_toSpec]
  exact Spec.map_preimage_unop (h ≫ b)

/-- The pullback of the universal step-`j` quotient along `quotientFlagAffineMorphism` is the
pullback of the step-`j` quotient of `F`. -/
def quotientFlagAffineIso (j : Fin (n+1)) :
    (Scheme.Modules.pullback (quotientFlagAffineMorphism R b F A h)).obj
      (selectedFlagUniversalTarget R n j) ≅
    (Scheme.Modules.pullback h).obj (F.target j) := by
  letI : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  exact affineQuotientFlagUniversalIso R A (F.pullback h) j

/-- At every flag stage, the affine universal target isomorphism preserves the quotient map. -/
@[reassoc]
theorem quotientFlagAffineIso_source (j : Fin (n+1)) :
    coordinatePullbackQuotient (quotientFlagAffineMorphism R b F A h)
        (selectedFlagUniversalQuotient R n j) ≫
      (quotientFlagAffineIso R b F A h j).hom =
        coordinatePullbackQuotient h (F.quotient j) := by
  let : Algebra R A := ((Spec.fullyFaithful.preimage (h ≫ b)).unop.hom).toAlgebra
  exact affineQuotientFlagUniversalIso_source R A (F.pullback h) j

end FlagVarieties.Foundations.QuotientCharts
