import SchubertSandwich.FlagVarieties.Flag.ActionCoordinates
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# General-linear module objects on flag schemes

The general-linear action on the complete flag scheme satisfies the unit and multiplication laws
over the coefficient spectrum. It therefore defines a module object in the cartesian monoidal
slice category.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonObj MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-! ### The action as a morphism of the slice category

The monoidal structure on `Over (Spec R)` is Mathlib's cartesian one
(`AlgebraicGeometry.instCartesianMonoidalCategoryOver`), as for Tau Ceti's group schemes. -/

/-- The flag scheme as an object of the slice category over `Spec R`. -/
abbrev generalLinearFlagOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (selectedFlagChartSchemeToSpec R n)

private abbrev G : Over (Spec (CommRingCat.of R)) :=
  (TauCeti.GeneralLinear.groupScheme R n).X

private abbrev X : Over (Spec (CommRingCat.of R)) :=
  generalLinearFlagOver R n

/-- The varying action, as a morphism `GLₙ ⊗ Flₙ ⟶ Flₙ` of the slice category. -/
def generalLinearFlagOverAction : G R n ⊗ X R n ⟶ X R n :=
  Over.homMk (generalLinearFlagAction R n) (by
    change generalLinearFlagAction R n ≫ selectedFlagChartSchemeToSpec R n =
      pullback.fst _ _ ≫ (TauCeti.GeneralLinear.groupScheme R n).X.hom
    rw [generalLinearFlagAction_toSpec]
    exact pullback.condition.symm)


/-! ### The unit law -/

private theorem generalLinearGroupPoint_unit_eq_one :
    generalLinearGroupPoint R R n (generalLinearUnitAlgebraPoint R R n) =
      η[(TauCeti.GeneralLinear.groupScheme R n).X].left := by
  rw [TauCeti.GeneralLinear.groupScheme_one_left]
  unfold generalLinearGroupPoint generalLinearUnitAlgebraPoint
  congr 1

/-- The categorical insertion of the unit into `G × X` is the unit section of the foundations,
after the left unitor. -/
theorem generalLinearFlagOverAction_unit_input :
    (η[G R n] ▷ X R n).left =
      (λ_ (X R n)).hom.left ≫ generalLinearFlagUnitSection R n := by
  apply pullback.hom_ext
  · change (η[G R n] ▷ X R n).left ≫
        pullback.fst (TauCeti.GeneralLinear.groupScheme R n).X.hom
          (selectedFlagChartSchemeToSpec R n) =
      ((λ_ (X R n)).hom.left ≫ generalLinearFlagUnitSection R n) ≫
        pullback.fst (TauCeti.GeneralLinear.groupScheme R n).X.hom
          (selectedFlagChartSchemeToSpec R n)
    simp only [generalLinearFlagUnitSection, generalLinearFlagProduct,
      pullback.lift_fst, Category.assoc,
      generalLinearGroupPoint_unit_eq_one, Over.leftUnitor_hom_left]
    have hw := Over.whiskerRight_left_fst (R := X R n) (η[G R n])
    change (η[G R n] ▷ X R n).left ≫
        pullback.fst (TauCeti.GeneralLinear.groupScheme R n).X.hom
          (selectedFlagChartSchemeToSpec R n) =
      pullback.fst (𝟙_ (Over (Spec (CommRingCat.of R)))).hom
        (selectedFlagChartSchemeToSpec R n) ≫ η[G R n].left at hw
    calc
      _ = pullback.fst (𝟙_ (Over (Spec (CommRingCat.of R)))).hom
          (selectedFlagChartSchemeToSpec R n) ≫ η[G R n].left := by
            simpa only [X, G] using hw
      _ = _ := by
        change pullback.fst (𝟙 (Spec (CommRingCat.of R)))
            (selectedFlagChartSchemeToSpec R n) ≫ η[G R n].left =
          (pullback.snd (𝟙 (Spec (CommRingCat.of R)))
            (selectedFlagChartSchemeToSpec R n) ≫ selectedFlagChartSchemeToSpec R n) ≫
              η[G R n].left
        have hc : pullback.fst (𝟙 (Spec (CommRingCat.of R)))
            (selectedFlagChartSchemeToSpec R n) =
          pullback.snd (𝟙 (Spec (CommRingCat.of R)))
            (selectedFlagChartSchemeToSpec R n) ≫ selectedFlagChartSchemeToSpec R n := by
          simpa only [Category.comp_id] using
            (pullback.condition (f := 𝟙 (Spec (CommRingCat.of R)))
              (g := selectedFlagChartSchemeToSpec R n))
        exact congrArg (fun h => h ≫ η[G R n].left) hc
  · change (η[G R n] ▷ X R n).left ≫
        pullback.snd (TauCeti.GeneralLinear.groupScheme R n).X.hom
          (selectedFlagChartSchemeToSpec R n) =
      ((λ_ (X R n)).hom.left ≫ generalLinearFlagUnitSection R n) ≫
        pullback.snd (TauCeti.GeneralLinear.groupScheme R n).X.hom
          (selectedFlagChartSchemeToSpec R n)
    simp only [generalLinearFlagUnitSection, generalLinearFlagProduct,
      pullback.lift_snd, Category.assoc, Over.leftUnitor_hom_left]
    have hw := Over.whiskerRight_left_snd (R := X R n) (η[G R n])
    change (η[G R n] ▷ X R n).left ≫
        pullback.snd (TauCeti.GeneralLinear.groupScheme R n).X.hom
          (selectedFlagChartSchemeToSpec R n) =
      pullback.snd (𝟙_ (Over (Spec (CommRingCat.of R)))).hom
        (selectedFlagChartSchemeToSpec R n) at hw
    calc
      _ = pullback.snd (𝟙_ (Over (Spec (CommRingCat.of R)))).hom
          (selectedFlagChartSchemeToSpec R n) := by
            simpa only [X, G] using hw
      _ = _ := by simp

/-- The unit acts trivially, as a morphism of the slice category. -/
theorem generalLinearFlagOverAction_one :
    η[G R n] ▷ X R n ≫ generalLinearFlagOverAction R n = (λ_ (X R n)).hom := by
  apply Over.OverMorphism.ext
  change (η[G R n] ▷ X R n).left ≫ generalLinearFlagAction R n = (λ_ (X R n)).hom.left
  rw [generalLinearFlagOverAction_unit_input, Category.assoc, generalLinearFlagAction_unit]
  exact Category.comp_id _

/-! ### The multiplication law -/

private theorem doubleSource_inner_base :
    ((G R n ⊗ X R n).hom : (G R n ⊗ X R n).left ⟶ Spec (CommRingCat.of R)) =
      generalLinearFlagToSpec R n := by
  change pullback.fst (G R n).hom (X R n).hom ≫ (G R n).hom =
    pullback.snd (G R n).hom (X R n).hom ≫ selectedFlagChartSchemeToSpec R n
  exact pullback.condition

/-- The coordinate presentation of the outer factor identifies the iterated categorical product
`G ⊗ (G ⊗ X)` with the double product of the foundations. -/
def generalLinearFlagDoubleSourceIso :
    (G R n ⊗ (G R n ⊗ X R n)).left ≅ generalLinearFlagDoubleProduct R n := by
  have h₁ : (G R n).hom ≫ 𝟙 (Spec (CommRingCat.of R)) =
      (TauCeti.GeneralLinear.groupSchemeSpecIso R n).hom ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (TauCeti.GeneralLinear.CoordinateRing R n))) := by
    simpa only [Category.comp_id] using TauCeti.GeneralLinear.groupScheme_X_hom R n
  have h₂ : (G R n ⊗ X R n).hom ≫ 𝟙 (Spec (CommRingCat.of R)) =
      𝟙 (G R n ⊗ X R n).left ≫ generalLinearFlagToSpec R n := by
    rw [Category.comp_id, Category.id_comp]
    exact doubleSource_inner_base R n
  let m : (G R n ⊗ (G R n ⊗ X R n)).left ⟶ generalLinearFlagDoubleProduct R n :=
    pullback.map
    (G R n).hom (G R n ⊗ X R n).hom
    (Spec.map (CommRingCat.ofHom
      (algebraMap R (TauCeti.GeneralLinear.CoordinateRing R n))))
    (generalLinearFlagToSpec R n)
    (TauCeti.GeneralLinear.groupSchemeSpecIso R n).hom
    (𝟙 (G R n ⊗ X R n).left) (𝟙 (Spec (CommRingCat.of R)))
    h₁ h₂
  letI : IsIso (𝟙 (G R n ⊗ X R n).left) := IsIso.id _
  letI : IsIso (𝟙 (Spec (CommRingCat.of R))) := IsIso.id _
  haveI : IsIso m := by
    dsimp [m]
    exact Limits.pullback.map_isIso _ _ _ _ _ _ _ _ _
  exact asIso m

/-- The double-action source comparison preserves its outer general-linear coordinate. -/
@[reassoc] theorem generalLinearFlagDoubleSourceIso_outer :
    (generalLinearFlagDoubleSourceIso R n).hom ≫ generalLinearFlagOuterCoordinate R n =
      pullback.fst (G R n).hom (G R n ⊗ X R n).hom ≫
        (TauCeti.GeneralLinear.groupSchemeSpecIso R n).hom := by
  dsimp only [generalLinearFlagDoubleSourceIso, generalLinearFlagOuterCoordinate,
    pullback.map, asIso]
  exact pullback.lift_fst _ _ _

/-- The double-action source comparison preserves its inner group-and-flag projection. -/
@[reassoc] theorem generalLinearFlagDoubleSourceIso_inner :
    (generalLinearFlagDoubleSourceIso R n).hom ≫ generalLinearFlagInnerProduct R n =
      pullback.snd (G R n).hom (G R n ⊗ X R n).hom := by
  dsimp only [generalLinearFlagDoubleSourceIso, generalLinearFlagInnerProduct,
    pullback.map, asIso]
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The comparison from the left-associated categorical triple product to the double product
of the foundations. -/
def GeneralLinearFlag.categoricalDoubleComparison :
    ((G R n ⊗ G R n) ⊗ X R n).left ⟶ generalLinearFlagDoubleProduct R n :=
  (α_ (G R n) (G R n) (X R n)).hom.left ≫ (generalLinearFlagDoubleSourceIso R n).hom

/-- The categorical double-action comparison preserves the outer general-linear factor. -/
@[reassoc] theorem GeneralLinearFlag.categoricalDoubleComparison_outer :
    GeneralLinearFlag.categoricalDoubleComparison R n ≫ generalLinearFlagOuterCoordinate R n =
      (pullback.fst (G R n ⊗ G R n).hom (X R n).hom ≫
        pullback.fst (G R n).hom (G R n).hom) ≫
        (TauCeti.GeneralLinear.groupSchemeSpecIso R n).hom := by
  unfold GeneralLinearFlag.categoricalDoubleComparison
  rw [Category.assoc, generalLinearFlagDoubleSourceIso_outer, ← Category.assoc]
  exact congrArg (fun h => h ≫ (TauCeti.GeneralLinear.groupSchemeSpecIso R n).hom)
    (Over.associator_hom_left_fst (G R n) (G R n) (X R n))

/-- The categorical double-action comparison identifies the inner group-and-flag pair with the
projection after reassociation. -/
@[reassoc] theorem GeneralLinearFlag.categoricalDoubleComparison_inner :
    GeneralLinearFlag.categoricalDoubleComparison R n ≫ generalLinearFlagInnerProduct R n =
      (α_ (G R n) (G R n) (X R n)).hom.left ≫
        pullback.snd (G R n).hom (G R n ⊗ X R n).hom := by
  unfold GeneralLinearFlag.categoricalDoubleComparison
  rw [Category.assoc, generalLinearFlagDoubleSourceIso_inner]

/-- The categorical double-action comparison recovers the ordered pair of general-linear
factors. -/
@[reassoc] theorem GeneralLinearFlag.categoricalDoubleComparison_pair :
    GeneralLinearFlag.categoricalDoubleComparison R n ≫ generalLinearFlagGroupPair R n =
      pullback.fst (G R n ⊗ G R n).hom (X R n).hom := by
  apply pullback.hom_ext
  · change (GeneralLinearFlag.categoricalDoubleComparison R n ≫
        generalLinearFlagGroupPair R n) ≫ pullback.fst (G R n).hom (G R n).hom =
      pullback.fst (G R n ⊗ G R n).hom (X R n).hom ≫ pullback.fst (G R n).hom (G R n).hom
    rw [Category.assoc, generalLinearFlagGroupPair_fst, ← Category.assoc,
      GeneralLinearFlag.categoricalDoubleComparison_outer, Category.assoc]
    simp only [Iso.hom_inv_id, Category.comp_id]
  · change (GeneralLinearFlag.categoricalDoubleComparison R n ≫
        generalLinearFlagGroupPair R n) ≫ pullback.snd (G R n).hom (G R n).hom =
      pullback.fst (G R n ⊗ G R n).hom (X R n).hom ≫ pullback.snd (G R n).hom (G R n).hom
    rw [Category.assoc, generalLinearFlagGroupPair_snd, ← Category.assoc,
      GeneralLinearFlag.categoricalDoubleComparison_inner, Category.assoc]
    change (α_ (G R n) (G R n) (X R n)).hom.left ≫
        pullback.snd (G R n).hom (G R n ⊗ X R n).hom ≫
          pullback.fst (G R n).hom (X R n).hom =
      pullback.fst (G R n ⊗ G R n).hom (X R n).hom ≫ pullback.snd (G R n).hom (G R n).hom
    exact Over.associator_hom_left_snd_fst (G R n) (G R n) (X R n)

/-- The categorical multiplication insertion is the multiplied point of the foundations,
after the comparison. -/
theorem GeneralLinearFlag.categoricalMultipliedPoint :
    (μ[G R n] ▷ X R n).left =
      GeneralLinearFlag.categoricalDoubleComparison R n ≫
        generalLinearFlagMultipliedPoint R n := by
  apply pullback.hom_ext
  · change (μ[G R n] ▷ X R n).left ≫ pullback.fst (G R n).hom (X R n).hom =
      (GeneralLinearFlag.categoricalDoubleComparison R n ≫
        generalLinearFlagMultipliedPoint R n) ≫ generalLinearFlagGroup R n
    conv_rhs => rw [Category.assoc, GeneralLinearFlag.multipliedPoint_group_mul,
      ← Category.assoc, GeneralLinearFlag.categoricalDoubleComparison_pair]
    exact Over.whiskerRight_left_fst (R := X R n) (μ[G R n])
  · change (μ[G R n] ▷ X R n).left ≫ pullback.snd (G R n).hom (X R n).hom =
      (GeneralLinearFlag.categoricalDoubleComparison R n ≫
        generalLinearFlagMultipliedPoint R n) ≫ generalLinearFlagPoint R n
    conv_rhs => rw [Category.assoc, generalLinearFlagMultipliedPoint_point,
      ← Category.assoc, GeneralLinearFlag.categoricalDoubleComparison_inner, Category.assoc]
    rw [Over.whiskerRight_left_snd]
    exact (Over.associator_hom_left_snd_snd (G R n) (G R n) (X R n)).symm

/-- Whiskering the action by the outer factor is the successive point of the foundations. -/
theorem GeneralLinearFlag.categoricalSuccessivePoint :
    (G R n ◁ generalLinearFlagOverAction R n).left =
      (generalLinearFlagDoubleSourceIso R n).hom ≫ generalLinearFlagSuccessivePoint R n := by
  apply pullback.hom_ext
  · change (G R n ◁ generalLinearFlagOverAction R n).left ≫
        pullback.fst (G R n).hom (X R n).hom =
      ((generalLinearFlagDoubleSourceIso R n).hom ≫
        generalLinearFlagSuccessivePoint R n) ≫ generalLinearFlagGroup R n
    conv_rhs => rw [Category.assoc, generalLinearFlagSuccessivePoint_group,
      ← Category.assoc, generalLinearFlagDoubleSourceIso_outer, Category.assoc]
    rw [Over.whiskerLeft_left_fst]
    simp only [Iso.hom_inv_id, Category.comp_id]
  · change (G R n ◁ generalLinearFlagOverAction R n).left ≫
        pullback.snd (G R n).hom (X R n).hom =
      ((generalLinearFlagDoubleSourceIso R n).hom ≫
        generalLinearFlagSuccessivePoint R n) ≫ generalLinearFlagPoint R n
    conv_rhs => rw [Category.assoc, generalLinearFlagSuccessivePoint_point,
      ← Category.assoc, generalLinearFlagDoubleSourceIso_inner]
    exact Over.whiskerLeft_left_snd (generalLinearFlagOverAction R n)

/-- Compatibility of the action with the group multiplication, in the slice category. -/
theorem generalLinearFlagOverAction_mul :
    μ[G R n] ▷ X R n ≫ generalLinearFlagOverAction R n =
      (α_ (G R n) (G R n) (X R n)).hom ≫
        G R n ◁ generalLinearFlagOverAction R n ≫ generalLinearFlagOverAction R n := by
  apply Over.OverMorphism.ext
  change (μ[G R n] ▷ X R n).left ≫ generalLinearFlagAction R n =
    ((α_ (G R n) (G R n) (X R n)).hom.left ≫
      (G R n ◁ generalLinearFlagOverAction R n).left) ≫ generalLinearFlagAction R n
  have hmul : generalLinearFlagMultipliedPoint R n ≫ generalLinearFlagAction R n =
      generalLinearFlagSuccessivePoint R n ≫ generalLinearFlagAction R n :=
    generalLinearFlagAction_mul R n
  rw [GeneralLinearFlag.categoricalMultipliedPoint, Category.assoc, hmul,
    GeneralLinearFlag.categoricalSuccessivePoint, GeneralLinearFlag.categoricalDoubleComparison]
  simp only [Category.assoc]

/-- Tau Ceti's general-linear group object acts on the flag scheme, in the cartesian monoidal
slice category over `Spec R`. -/
instance instGeneralLinearFlagModObj :
    ModObj (TauCeti.GeneralLinear.groupScheme R n).X (generalLinearFlagOver R n) where
  smul := generalLinearFlagOverAction R n
  one_smul := generalLinearFlagOverAction_one R n
  mul_smul := generalLinearFlagOverAction_mul R n


end FlagVarieties.Foundations.QuotientCharts
