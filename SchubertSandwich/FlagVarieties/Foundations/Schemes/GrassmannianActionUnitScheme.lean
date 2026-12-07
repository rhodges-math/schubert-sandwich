import SchubertSandwich.FlagVarieties.Foundations.Schemes.GeneralLinearGrassmannianLawsUnit

/-! The unit section and its scheme-level action law. -/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [CommRing R] (n d : ℕ)

/-- The section `Q ↦ (1, Q)` of the projection `GLₙ ×_R Gr ⟶ Gr`. -/
def generalLinearGrassmannianUnitSection :
    selectedChartScheme R n d ⟶ generalLinearGrassmannianProduct R n d :=
  pullback.lift
    (selectedChartSchemeToSpec R n d ≫
      generalLinearGroupPoint R R n (generalLinearUnitAlgebraPoint R R n))
    (𝟙 (selectedChartScheme R n d)) (by
      have hu : generalLinearGroupPoint R R n (generalLinearUnitAlgebraPoint R R n) ≫
          (TauCeti.GeneralLinear.groupScheme R n).X.hom = 𝟙 _ := by
        rw [generalLinearGroupPoint_toSpec]
        simp
      rw [Category.assoc, hu]
      simp)

/-- The group projection of the unit section is the constant unit point over the base. -/
@[reassoc] theorem GeneralLinearGrassmannian.unitSection_group :
    generalLinearGrassmannianUnitSection R n d ≫
      generalLinearGrassmannianGroup R n d =
    selectedChartSchemeToSpec R n d ≫
      generalLinearGroupPoint R R n (generalLinearUnitAlgebraPoint R R n) := by
  exact pullback.lift_fst _ _ _

/-- The Grassmannian projection of the unit section is the identity. -/
@[reassoc] theorem GeneralLinearGrassmannian.unitSection_point :
    generalLinearGrassmannianUnitSection R n d ≫
      generalLinearGrassmannianPoint R n d = 𝟙 _ := by
  exact pullback.lift_snd _ _ _


end FlagVarieties.Foundations.QuotientCharts
