import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedQuotientCoverOverlap

/-!
# A scheme morphism from every finite-projective coordinate quotient

Principal presentations exist for the quotient and their overlap maps
agree. Gluing therefore yields a morphism to the selected-chart scheme.
The result is independent of the chosen cover and normalized presentations.
The converse classification of scheme morphisms by quotients is
`Schemes/SelectedAffineClassification.lean` (affine sources) and
`Schemes/GlobalLocallyFreeQuotient.lean` (arbitrary schemes).
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {n d : ℕ} {P : Module.Grassmannian A (Fin n → A) d}

namespace SelectedQuotientCover

variable (D E : SelectedQuotientCover R A P)

/-- The global scheme map obtained from a quotient's local presentations. -/
def toScheme : Spec (CommRingCat.of A) ⟶ selectedChartScheme R n d :=
  D.schemeCover.glueMorphisms D.chartMap (D.overlap D)

/-- Its restriction is the original normalized quotient presentation. -/
@[reassoc (attr := simp)] theorem ι_toScheme (i : D.index) :
    D.schemeCover.f i ≫ D.toScheme = D.chartMap i :=
  D.schemeCover.ι_glueMorphisms D.chartMap (D.overlap D) i

/-- Two independently chosen covers and presentations give the same full scheme map. -/
theorem toScheme_independent : D.toScheme = E.toScheme := by
  apply D.schemeCover.hom_ext
  intro i
  change D.index at i
  refine (D.ι_toScheme i).trans ?_
  apply Scheme.Cover.hom_ext (E.schemeCover.pullback₁ (D.schemeCover.f i))
  intro j
  change E.index at j
  change pullback.fst (D.schemeCover.f i) (E.schemeCover.f j) ≫ D.chartMap i =
    pullback.fst (D.schemeCover.f i) (E.schemeCover.f j) ≫ D.schemeCover.f i ≫ E.toScheme
  calc
    _ = pullback.snd (D.schemeCover.f i) (E.schemeCover.f j) ≫ E.chartMap j :=
      D.overlap E i j
    _ = pullback.snd (D.schemeCover.f i) (E.schemeCover.f j) ≫
        (E.schemeCover.f j ≫ E.toScheme) :=
      congrArg (fun g => pullback.snd (D.schemeCover.f i) (E.schemeCover.f j) ≫ g)
        (E.ι_toScheme j).symm
    _ = _ := (pullback.condition_assoc
      (f := D.schemeCover.f i) (g := E.schemeCover.f j) E.toScheme).symm

/-- The global map respects the original coefficient ring. -/
@[reassoc] theorem toScheme_toSpec :
    D.toScheme ≫ selectedChartSchemeToSpec R n d =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  apply D.schemeCover.hom_ext
  intro i
  change D.index at i
  let f : Spec (CommRingCat.of (Localization.Away (D.element i))) ⟶
      Spec (CommRingCat.of A) := D.schemeCover.f i
  change f ≫ (D.toScheme ≫ selectedChartSchemeToSpec R n d) =
    f ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hrestrict : f ≫ D.toScheme = D.chartMap i := D.ι_toScheme i
  calc
    _ = (f ≫ D.toScheme) ≫ selectedChartSchemeToSpec R n d :=
      (Category.assoc _ _ _).symm
    _ = D.chartMap i ≫ selectedChartSchemeToSpec R n d :=
      congrArg (fun g => g ≫ selectedChartSchemeToSpec R n d) hrestrict
    _ = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (D.element i)))) :=
      selectedChartPointMap_toSpec R (D.selection i) (D.evaluation i)
    _ = _ := (spec_map_algHom_toSpec R
      (IsScalarTower.toAlgHom R A (Localization.Away (D.element i)))).symm

end SelectedQuotientCover

/-- Every finite-projective quotient determines a map to the glued chart scheme. -/
def selectedQuotientMorphism (R : Type u) [CommRing R] {A : Type u}
    [CommRing A] [Algebra R A] {n d : ℕ}
    (P : Module.Grassmannian A (Fin n → A) d) :
    Spec (CommRingCat.of A) ⟶ selectedChartScheme R n d :=
  (selectedQuotientCover R A P).toScheme

/-- Any valid local presentation cover computes the unconditional quotient morphism. -/
theorem SelectedQuotientCover.toScheme_eq (D : SelectedQuotientCover R A P) :
    D.toScheme = selectedQuotientMorphism R P :=
  D.toScheme_independent (selectedQuotientCover R A P)

/-- Local presentations compute the unconditional map without a chosen global basis. -/
@[reassoc] theorem SelectedQuotientCover.ι_selectedQuotientMorphism
    (D : SelectedQuotientCover R A P) (i : D.index) :
    D.schemeCover.f i ≫ selectedQuotientMorphism R P = D.chartMap i := by
  rw [← D.toScheme_eq, D.ι_toScheme]

/-- The unconditional quotient map is a morphism over the coefficient base. -/
@[reassoc] theorem selectedQuotientMorphism_toSpec :
    selectedQuotientMorphism R P ≫ selectedChartSchemeToSpec R n d =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
  (selectedQuotientCover R A P).toScheme_toSpec

end FlagVarieties.Foundations.QuotientCharts
