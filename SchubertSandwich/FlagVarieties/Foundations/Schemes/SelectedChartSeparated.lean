import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedChartOverlapClosed
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedUniversalOverlap
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Separatedness of the quotient Grassmannian

On every pair of the original affine charts, the relative diagonal is the
closed immersion of the determinant intersection proved earlier.
The affine-cover criterion then proves separatedness of the glued scheme.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (R : Type u) [CommRing R] {n d : ℕ} (a b : Fin d ↪ Fin n)

/-- The chart pullback comparison identifies the relative diagonal with the overlap map to the
product. -/
theorem selectedChartDiagonal_comparison :
    (selectedChartOverlap_isPullback R a b).isoPullback.hom ≫
      pullback.mapDesc (selectedChartSchemeChart R n d a) (selectedChartSchemeChart R n d b)
        (selectedChartSchemeToSpec R n d) ≫
      (pullback.congrHom (selectedChartSchemeChart_toSpec R n d a)
        (selectedChartSchemeChart_toSpec R n d b)).hom =
      selectedChartOverlapToProduct R a b := by
  apply pullback.hom_ext
  · simp [pullback.mapDesc]
  · simp [pullback.mapDesc]

/-- The relative diagonal restricted to a pair of selected charts is a closed immersion. -/
instance selectedChartDiagonal_isClosedImmersion :
    IsClosedImmersion (pullback.mapDesc
      (selectedChartSchemeChart R n d a) (selectedChartSchemeChart R n d b)
      (selectedChartSchemeToSpec R n d)) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
    (selectedChartOverlap_isPullback R a b).isoPullback.hom]
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _
    (pullback.congrHom (selectedChartSchemeChart_toSpec R n d a)
      (selectedChartSchemeChart_toSpec R n d b)).hom]
  rw [Category.assoc, selectedChartDiagonal_comparison]
  infer_instance

/-- The original glued quotient scheme is separated over its coefficient ring. -/
instance selectedChartSchemeToSpec_isSeparated (n d : ℕ) :
    IsSeparated (selectedChartSchemeToSpec R n d) := by
  let Q : AffineTargetMorphismProperty.{u} :=
    fun X _ f => IsAffine X ∧ Function.Surjective f.appTop
  let hP : HasAffineProperty @IsClosedImmersion.{u} Q :=
    IsClosedImmersion.hasAffineProperty
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  apply (@HasAffineProperty.diagonal_iff.{u} @IsClosedImmersion.{u}
    Q hP _ _ (selectedChartSchemeToSpec R n d) inferInstance).mp
  let : Q.IsLocal :=
    @HasAffineProperty.isLocal_affineProperty @IsClosedImmersion.{u} Q hP
  let C := (selectedChartGlueData R n d).openCover
  have : ∀ i, IsAffine (C.X i) := fun _ => inferInstanceAs (IsAffine
    (Spec (CommRingCat.of (MvPolynomial (Fin d × Fin (n-d)) R))))
  refine AffineTargetMorphismProperty.diagonal_of_openCover_source
    (Q := Q)
    (selectedChartSchemeToSpec R n d) C ?_
  intro i j
  apply (@HasAffineProperty.iff_of_isAffine.{u} @IsClosedImmersion.{u} Q hP
    _ _ _ inferInstance).mp
  exact selectedChartDiagonal_isClosedImmersion R i.down j.down

/-- The selected Grassmannian chart scheme is separated. -/
instance selectedChartScheme_isSeparated (n d : ℕ) :
    (selectedChartScheme R n d).IsSeparated := by
  constructor
  rw [← terminal.comp_from (selectedChartSchemeToSpec R n d)]
  infer_instance

end FlagVarieties.Foundations.QuotientCharts
