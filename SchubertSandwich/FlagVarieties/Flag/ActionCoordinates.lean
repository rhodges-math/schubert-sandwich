import SchubertSandwich.FlagVarieties.Foundations.Schemes.GeneralLinearFlagLawsGroup
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Coordinate projections for the general-linear flag action

Tensor-product coordinate maps identify the two projections of a pair of general-linear factors.
These identities express the group coordinate of their multiplied action point.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonObj MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

universe u

/-! ### The two projections of the tensor presentation of `GLₙ × GLₙ` -/

private theorem tensorSpecIso_inv_fst_naturality
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    (Scheme.Spec.mapIso
        (Algebra.TensorProduct.congr e e).toRingEquiv.toCommRingCatIso.op).inv ≫
      (pullbackSpecIso R B B).inv ≫
        pullback.fst
          (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
    Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[R] A))) ≫
      (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).inv := by
  rw [pullbackSpecIso_inv_fst']
  simp only [Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map,
    Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_inv,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  simp [Algebra.TensorProduct.congr_symm_apply]

private theorem tensorSpecIso_inv_snd_naturality
    (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    (Scheme.Spec.mapIso
        (Algebra.TensorProduct.congr e e).toRingEquiv.toCommRingCatIso.op).inv ≫
      (pullbackSpecIso R B B).inv ≫
        pullback.snd
          (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom : A →+* A ⊗[R] A)) ≫
      (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).inv := by
  rw [pullbackSpecIso_inv_snd]
  simp only [Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map,
    Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_inv,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  simp [Algebra.TensorProduct.congr_symm_apply]

variable (R : Type u) [CommRing R] (n : ℕ)

private theorem groupScheme_X_hom_hopf :
    (TauCeti.GeneralLinear.groupScheme R n).X.hom =
      eqToHom (TauCeti.GeneralLinear.groupScheme_X_left R n) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n))) := by
  unfold TauCeti.GeneralLinear.groupScheme
  convert TauCeti.hopfSpec_obj_X_hom R
    (TauCeti.GeneralLinear.coordinateHopfAlgebra R n) using 1

/-- Under the affine tensor presentation of two general-linear factors, the first projection is
induced by the left coordinate-ring inclusion. -/
theorem glTensorProjection_fst :
    (TauCeti.GeneralLinear.groupSchemeMulSourceIso R n).inv ≫
      pullback.fst (TauCeti.GeneralLinear.groupScheme R n).X.hom
        (TauCeti.GeneralLinear.groupScheme R n).X.hom =
    Spec.map (CommRingCat.ofHom
      (algebraMap (TauCeti.GeneralLinear.CoordinateRing R n)
        ((TauCeti.GeneralLinear.CoordinateRing R n) ⊗[R]
          (TauCeti.GeneralLinear.CoordinateRing R n)))) ≫
      (TauCeti.GeneralLinear.groupSchemeSpecIso R n).inv := by
  unfold TauCeti.GeneralLinear.groupSchemeMulSourceIso
    TauCeti.GeneralLinear.groupSchemeSpecIso
  simp only [Iso.trans_inv, Category.assoc]
  have hGL := TauCeti.GeneralLinear.groupScheme_X_left R n
  have hHom := groupScheme_X_hom_hopf R n
  cases hGL
  cases hHom
  simp only [eqToIso.inv]
  exact tensorSpecIso_inv_fst_naturality R
    (TauCeti.GeneralLinear.CoordinateRing R n)
    (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
    (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n)

/-- Under the affine tensor presentation of two general-linear factors, the second projection
is induced by the right coordinate-ring inclusion. -/
theorem glTensorProjection_snd :
    (TauCeti.GeneralLinear.groupSchemeMulSourceIso R n).inv ≫
      pullback.snd (TauCeti.GeneralLinear.groupScheme R n).X.hom
        (TauCeti.GeneralLinear.groupScheme R n).X.hom =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight.toRingHom :
        TauCeti.GeneralLinear.CoordinateRing R n →+*
          (TauCeti.GeneralLinear.CoordinateRing R n) ⊗[R]
            (TauCeti.GeneralLinear.CoordinateRing R n))) ≫
      (TauCeti.GeneralLinear.groupSchemeSpecIso R n).inv := by
  unfold TauCeti.GeneralLinear.groupSchemeMulSourceIso
    TauCeti.GeneralLinear.groupSchemeSpecIso
  simp only [Iso.trans_inv, Category.assoc]
  have hGL := TauCeti.GeneralLinear.groupScheme_X_left R n
  have hHom := groupScheme_X_hom_hopf R n
  cases hGL
  cases hHom
  simp only [eqToIso.inv]
  exact tensorSpecIso_inv_snd_naturality R
    (TauCeti.GeneralLinear.CoordinateRing R n)
    (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
    (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R n)

/-! ### The coordinate pair of group elements is the categorical pair -/

/-- The first projection of the group pair recovers the outer general-linear coordinate of the
double-action source. -/
theorem generalLinearFlagGroupPair_fst :
    generalLinearFlagGroupPair R n ≫
      pullback.fst (TauCeti.GeneralLinear.groupScheme R n).X.hom
        (TauCeti.GeneralLinear.groupScheme R n).X.hom =
    generalLinearFlagOuterCoordinate R n ≫
      (TauCeti.GeneralLinear.groupSchemeSpecIso R n).inv := by
  unfold generalLinearFlagGroupPair generalLinearFlagTensorCoordinates
  simp only [Category.assoc, glTensorProjection_fst]
  conv_lhs => rhs; rw [← Category.assoc, pullbackSpecIso_hom_fst']
  rw [← Category.assoc, generalLinearFlagCoordinatePair_outer]

/-- The second projection of the group pair recovers the group coordinate of the inner group-
and-flag pair. -/
theorem generalLinearFlagGroupPair_snd :
    generalLinearFlagGroupPair R n ≫
      pullback.snd (TauCeti.GeneralLinear.groupScheme R n).X.hom
        (TauCeti.GeneralLinear.groupScheme R n).X.hom =
    generalLinearFlagInnerProduct R n ≫ generalLinearFlagGroup R n := by
  unfold generalLinearFlagGroupPair generalLinearFlagTensorCoordinates
  simp only [Category.assoc, glTensorProjection_snd]
  have hs : (pullbackSpecIso R
        (TauCeti.GeneralLinear.CoordinateRing R n)
        (TauCeti.GeneralLinear.CoordinateRing R n)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom :
          TauCeti.GeneralLinear.CoordinateRing R n →+*
            (TauCeti.GeneralLinear.CoordinateRing R n) ⊗[R]
              (TauCeti.GeneralLinear.CoordinateRing R n))) =
      pullback.snd _ _ := pullbackSpecIso_hom_snd _ _ _
  conv_lhs => rhs; rw [← Category.assoc, hs]
  rw [← Category.assoc, generalLinearFlagCoordinatePair_inner]
  unfold generalLinearFlagCoordinateMap
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The group coordinate of the multiplied action point is the product of its two general-
linear factors. -/
@[reassoc] theorem GeneralLinearFlag.multipliedPoint_group_mul :
    generalLinearFlagMultipliedPoint R n ≫ generalLinearFlagGroup R n =
      generalLinearFlagGroupPair R n ≫
        μ[(TauCeti.GeneralLinear.groupScheme R n).X].left := by
  rw [generalLinearFlagMultipliedPoint_group, generalLinearFlagGroupPair_mul]

end FlagVarieties.Foundations.QuotientCharts
