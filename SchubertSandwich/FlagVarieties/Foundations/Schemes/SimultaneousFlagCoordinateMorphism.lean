import SchubertSandwich.FlagVarieties.Foundations.Schemes.SimultaneousFlagCoordinateGlue
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedQuotientMorphismNaturality

/-!
# Global flag-scheme morphism of a coordinate RingFlag

The compatible local incidence-chart maps glue over their proved common
principal-open cover. Every global Grassmannian projection is the intrinsic
morphism of the corresponding original quotient step.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory

universe u

variable {A : Type u} [CommRing A] {n : ℕ}
  (F : RingFlag A (Fin n → A) n)

/-- The global classifying map built from the original ring flag. -/
def simultaneousFlagMorphism :
    Spec (CommRingCat.of A) ⟶ selectedFlagChartScheme A n :=
  (simultaneousFlagCoordinateSchemeCover F).glueMorphisms
    (simultaneousFlagLocalMap F) (simultaneousFlagLocalMap_overlap F)

/-- Restriction to each common principal open is its original incidence point. -/
@[reassoc] theorem simultaneousFlagMorphism_local
    (i : SimultaneousFlagCoordinateIndex F) :
    (simultaneousFlagCoordinateSchemeCover F).f i ≫ simultaneousFlagMorphism F =
      simultaneousFlagLocalMap F i :=
  (simultaneousFlagCoordinateSchemeCover F).ι_glueMorphisms
    (simultaneousFlagLocalMap F) (simultaneousFlagLocalMap_overlap F) i

/-- Every projection of the glued map classifies precisely the original
quotient step, with no change to its ambient-coordinate kernel. -/
@[reassoc] theorem simultaneousFlagMorphism_step (j : Fin (n + 1)) :
    simultaneousFlagMorphism F ≫ selectedFlagChartSchemeStep A n j =
      selectedQuotientMorphism A (F.step j) := by
  apply (simultaneousFlagCoordinateSchemeCover F).hom_ext
  intro i
  change SimultaneousFlagCoordinateIndex F at i
  let f : Spec (CommRingCat.of (Localization.Away (simultaneousFlagCoordinateElement F i))) ⟶
      Spec (CommRingCat.of A) := (simultaneousFlagCoordinateSchemeCover F).f i
  change f ≫ (simultaneousFlagMorphism F ≫ selectedFlagChartSchemeStep A n j) =
    f ≫ selectedQuotientMorphism A (F.step j)
  have hlocal : f ≫ simultaneousFlagMorphism F = simultaneousFlagLocalMap F i :=
    simultaneousFlagMorphism_local F i
  have hbase : selectedQuotientMorphism A
      (coordinateGrassmannianBaseChange
        (Localization.Away (simultaneousFlagCoordinateElement F i)) (F.step j)) =
      f ≫ selectedQuotientMorphism A (F.step j) :=
    (selectedQuotientMorphism_baseChange (F.step j)).symm
  calc
    _ = simultaneousFlagLocalMap F i ≫ selectedFlagChartSchemeStep A n j := by
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (fun m => m ≫ selectedFlagChartSchemeStep A n j)
          hlocal)
    _ = simultaneousFlagIncidencePointMap F i ≫
        selectedFlagIncidenceChartStepMorphism A
          (simultaneousFlagCoordinateSelection F i) j := by
      exact (Category.assoc (simultaneousFlagIncidencePointMap F i) _ _).trans
        (congrArg (fun g => simultaneousFlagIncidencePointMap F i ≫ g)
          (selectedFlagChartSchemeChart_step A n (simultaneousFlagCoordinateSelection F i) j))
    _ = selectedQuotientMorphism A
        (coordinateGrassmannianBaseChange
          (Localization.Away (simultaneousFlagCoordinateElement F i)) (F.step j)) :=
      simultaneousFlagIncidencePointMap_step F i j
    _ = _ := hbase

/-- The global map is a morphism over the original coefficient spectrum. -/
@[reassoc] theorem simultaneousFlagMorphism_toSpec :
    simultaneousFlagMorphism F ≫ selectedFlagChartSchemeToSpec A n =
      𝟙 (Spec (CommRingCat.of A)) := by
  apply (simultaneousFlagCoordinateSchemeCover F).hom_ext
  intro i
  change SimultaneousFlagCoordinateIndex F at i
  let f : Spec (CommRingCat.of (Localization.Away (simultaneousFlagCoordinateElement F i))) ⟶
      Spec (CommRingCat.of A) := (simultaneousFlagCoordinateSchemeCover F).f i
  change f ≫ (simultaneousFlagMorphism F ≫ selectedFlagChartSchemeToSpec A n) = f ≫ 𝟙 _
  have hlocal : f ≫ simultaneousFlagMorphism F = simultaneousFlagLocalMap F i :=
    simultaneousFlagMorphism_local F i
  calc
    f ≫
        (simultaneousFlagMorphism F ≫ selectedFlagChartSchemeToSpec A n) =
      simultaneousFlagLocalMap F i ≫ selectedFlagChartSchemeToSpec A n := by
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (fun m => m ≫ selectedFlagChartSchemeToSpec A n)
            hlocal)
    _ = simultaneousFlagIncidencePointMap F i ≫
        selectedFlagIncidenceChartToSpec A
          (simultaneousFlagCoordinateSelection F i) := by
      exact (Category.assoc (simultaneousFlagIncidencePointMap F i) _ _).trans
        (congrArg (fun g => simultaneousFlagIncidencePointMap F i ≫ g)
          (selectedFlagChartSchemeChart_toSpec A n (simultaneousFlagCoordinateSelection F i)))
    _ = Spec.map (CommRingCat.ofHom
        (algebraMap A (Localization.Away (simultaneousFlagCoordinateElement F i)))) :=
      simultaneousFlagIncidencePointMap_toSpec F i
    _ = f ≫ 𝟙 (Spec (CommRingCat.of A)) := (Category.comp_id f).symm

end FlagVarieties.Foundations.QuotientCharts
