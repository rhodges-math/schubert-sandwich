import SchubertSandwich.FlagVarieties.Foundations.Schemes.FlagCoordinateRelativeMorphism
import SchubertSandwich.FlagVarieties.Foundations.Schemes.FlagAffineUniversalRecovery
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedFlagUniversalFamily
import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientFlagFamilyPullback
import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientFlagFamilyComparison

/-!
# Affine universal classification of quotient-sheaf flags

An arbitrary affine flag supplies its own original coordinate kernels and
simultaneous principal presentations. Their derived classifying map recovers
each original quotient and all adjacent arrows. No chosen basis, chart
compatibility, or existence of a classifying map is an input.
-/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] (A : CommRingCat.{u}) [Algebra R A]
  {n : ℕ} (F : QuotientFlagFamily (Spec A) n)

/-- The morphism `Spec A ⟶ Flₙ` classifying the family `F` of quotient flags on `Spec A`. -/
def affineQuotientFlagMorphism : Spec A ⟶ selectedFlagChartScheme R n :=
  simultaneousFlagRelativeMorphism R (F.toRingFlag A)

/-- The classifying morphism of an affine quotient flag preserves its structure map. -/
@[reassoc]
theorem affineQuotientFlagMorphism_toSpec :
    affineQuotientFlagMorphism R A F ≫ selectedFlagChartSchemeToSpec R n =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
  simultaneousFlagRelativeMorphism_toSpec R (F.toRingFlag A)

/-- Each Grassmannian component of the flag classifying morphism classifies the corresponding
quotient. -/
@[reassoc]
theorem affineQuotientFlagMorphism_step (j : Fin (n+1)) :
    affineQuotientFlagMorphism R A F ≫ selectedFlagChartSchemeStep R n j =
      selectedQuotientMorphism R ((F.toRingFlag A).step j) :=
  simultaneousFlagRelativeMorphism_step R (F.toRingFlag A) j

/-- The pullback of the universal step-`j` quotient along `affineQuotientFlagMorphism` is the
step-`j` quotient of `F`. -/
def affineQuotientFlagUniversalIso (j : Fin (n+1)) :
    (Scheme.Modules.pullback (affineQuotientFlagMorphism R A F)).obj
      (selectedFlagUniversalTarget R n j) ≅ F.target j :=
  selectedFlagAffineFamilyIso R A (affineQuotientFlagMorphism R A F) F
    (affineQuotientFlagMorphism_step R A F) j

/-- The flag universal-quotient comparison preserves the quotient map at each step. -/
@[reassoc]
theorem affineQuotientFlagUniversalIso_source (j : Fin (n+1)) :
    coordinatePullbackQuotient (affineQuotientFlagMorphism R A F)
        (selectedFlagUniversalQuotient R n j) ≫
      (affineQuotientFlagUniversalIso R A F j).hom = F.quotient j :=
  selectedFlagAffineFamilyIso_source R A (affineQuotientFlagMorphism R A F) F
    (affineQuotientFlagMorphism_step R A F) j

/-- The flag universal-quotient comparisons commute with all successive quotient transitions. -/
@[reassoc]
theorem AffineQuotient.flagUniversalIso_transition (j : Fin n) :
    (Scheme.Modules.pullback (affineQuotientFlagMorphism R A F)).map
        (selectedFlagUniversalTransition R n j) ≫
      (affineQuotientFlagUniversalIso R A F j.succ).hom =
    (affineQuotientFlagUniversalIso R A F j.castSucc).hom ≫ F.transition j :=
  QuotientFlagFamily.transition_natural_of_source
    ((selectedFlagUniversalFamily R n).pullback (affineQuotientFlagMorphism R A F)) F
    (fun j => (affineQuotientFlagUniversalIso R A F j).hom)
    (affineQuotientFlagUniversalIso_source R A F) j

/-- The affine quotient flag has a unique classifying morphism preserving its universal
quotients. -/
theorem affineQuotientFlagMorphism_unique
    (f : Spec A ⟶ selectedFlagChartScheme R n)
    (hf : f ≫ selectedFlagChartSchemeToSpec R n = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (e : ∀ j, (Scheme.Modules.pullback f).obj (selectedFlagUniversalTarget R n j) ≅ F.target j)
    (he : ∀ j, coordinatePullbackQuotient f (selectedFlagUniversalQuotient R n j) ≫
      (e j).hom = F.quotient j) : f = affineQuotientFlagMorphism R A F := by
  apply selectedFlagUniversalMorphism_unique R f (affineQuotientFlagMorphism R A F)
      (hf.trans (affineQuotientFlagMorphism_toSpec R A F).symm)
      (fun j => e j ≪≫ (affineQuotientFlagUniversalIso R A F j).symm)
  intro j
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, he j, ← affineQuotientFlagUniversalIso_source R A F j]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]


end FlagVarieties.Foundations.QuotientCharts
