import SchubertSandwich.SchubertIntersections.AlgebraicIncidence
import SchubertSandwich.SchubertIntersections.MatrixSchemePoints
import SchubertSandwich.SchubertIntersections.IncidenceProper

/-!
# Complex points of algebraic flag incidence

An analytic flag and two invertible matrices determine the corresponding
rational point of the algebraic incidence ambient product. The projections
recover the original flag and translating matrices.

## Main definitions

* `pairPoint` is the rational point of the translating-pair scheme.
* `ambientPoint` is the rational point of the incidence ambient scheme.

## Main results

* `ambientPoint_flagProjection` recovers the given flag.
* `ambientPoint_matrix₂` and `ambientPoint_matrix₃` recover the translating matrices.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

/-- An invertible matrix's scheme point has the identity scalar structure map. -/
theorem glPoint_toSpec {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    GLScheme.point R n (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) R)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) ≫ (GLOver R n).hom = 𝟙 _ := by
  simp only [GLScheme.point, generalLinearGroupPoint_toSpec, Algebra.algebraMap_self,
    CommRingCat.ofHom_id, Spec.map_id]

/-- A complex flag's scheme point is a point over the given scalar field. -/
theorem flagPoint_toSpec {n : ℕ} (P : CoordinateFlag ℂ n) :
    FlagScheme.ofRingFlag ℂ P ≫ FlagScheme.toSpec ℂ n = 𝟙 _ := by
  simp only [FlagScheme.ofRingFlag_toSpec, Algebra.algebraMap_self,
    CommRingCat.ofHom_id, Spec.map_id]

/-- The rational scheme point of two specified translating matrices. -/
def pairPoint {R : Type*} [CommRing R] {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin n) R) :
    Spec (CommRingCat.of R) ⟶ pairScheme R n :=
  pullback.lift
    (GLScheme.point R n (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) R)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)))
    (GLScheme.point R n (glPointOfMatrix R (h : Matrix (Fin n) (Fin n) R)
      ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)))
    ((glPoint_toSpec g).trans (glPoint_toSpec h).symm)

/-- The translating-pair point has the identity scalar structure map. -/
theorem pairPoint_toSpec {R : Type*} [CommRing R] {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin n) R) :
    pairPoint g h ≫ pairToSpec R n = 𝟙 _ := by
  rw [pairPoint, pairToSpec, pullback.lift_fst_assoc, glPoint_toSpec]

/-- The rational scheme point of an analytic flag and two translating matrices. -/
def ambientPoint {n : ℕ} (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ ambient ℂ n :=
  pullback.lift (FlagScheme.ofRingFlag ℂ P) (pairPoint g h)
    ((flagPoint_toSpec P).trans (pairPoint_toSpec g h).symm)

/-- The ambient rational point recovers the specified flag. -/
@[reassoc]
theorem ambientPoint_flagProjection {n : ℕ} (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPoint P g h ≫ flagProjection ℂ n = FlagScheme.ofRingFlag ℂ P := by
  rw [ambientPoint, flagProjection, pullback.lift_fst]

/-- The ambient rational point recovers the specified pair of matrices. -/
@[reassoc]
theorem ambientPoint_parameters {n : ℕ} (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPoint P g h ≫ parameters ℂ n = pairPoint g h := by
  rw [ambientPoint, parameters, pullback.lift_snd]

/-- The first ambient matrix is the first specified translating matrix. -/
@[reassoc]
theorem ambientPoint_matrix₂ {n : ℕ} (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPoint P g h ≫ matrix₂ ℂ n =
      GLScheme.point ℂ n (glPointOfMatrix ℂ (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) := by
  rw [matrix₂, ← Category.assoc, ambientPoint_parameters, pairPoint, pullback.lift_fst]

/-- The second ambient matrix is the second specified translating matrix. -/
@[reassoc]
theorem ambientPoint_matrix₃ {n : ℕ} (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPoint P g h ≫ matrix₃ ℂ n =
      GLScheme.point ℂ n (glPointOfMatrix ℂ (h : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)) := by
  rw [matrix₃, ← Category.assoc, ambientPoint_parameters, pairPoint, pullback.lift_snd]

/-- The scheme action on a matrix point transports the flag by that same matrix. -/
theorem action_glPointOfMatrix {n : ℕ} (P : CoordinateFlag ℂ n)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pullback.lift
      (GLScheme.point ℂ n (glPointOfMatrix ℂ (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)))
      (FlagScheme.ofRingFlag ℂ P)
      ((glPoint_toSpec g).trans (flagPoint_toSpec P).symm) ≫ FlagScheme.action ℂ n =
      FlagScheme.ofRingFlag ℂ
        (P.transport ((g : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' g.isUnit.invertible)) := by
  rw [FlagScheme.action_point, pointEquiv_glPointOfMatrix]

/-- The first inverse-translated ambient flag is the corresponding transported analytic flag. -/
@[reassoc]
theorem ambientPoint_translated₂ {n : ℕ} (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPoint P g h ≫ translated₂ ℂ n =
      FlagScheme.ofRingFlag ℂ (P.transport
        (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv'
          (g⁻¹).isUnit.invertible)) := by
  unfold translated₂
  rw [← Category.assoc]
  have hpoint : ambientPoint P g h ≫
      pullback.lift (matrix₂ ℂ n ≫ (GrpObj.inv (X := GLOver ℂ n)).left)
        (flagProjection ℂ n) (by
          rw [Category.assoc, Over.w]
          exact matrix₂_toSpec ℂ n) =
      pullback.lift
        (GLScheme.point ℂ n (glPointOfMatrix ℂ
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
          ((Matrix.isUnit_iff_isUnit_det _).mp (g⁻¹).isUnit)))
        (FlagScheme.ofRingFlag ℂ P)
        ((glPoint_toSpec g⁻¹).trans (flagPoint_toSpec P).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        ambientPoint_matrix₂, glSchemePoint_inv, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ambientPoint_flagProjection,
        pullback.lift_snd]
  rw [hpoint, action_glPointOfMatrix]

/-- The second inverse-translated ambient flag is the corresponding transported analytic flag. -/
@[reassoc]
theorem ambientPoint_translated₃ {n : ℕ} (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPoint P g h ≫ translated₃ ℂ n =
      FlagScheme.ofRingFlag ℂ (P.transport
        (((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv'
          (h⁻¹).isUnit.invertible)) := by
  unfold translated₃
  rw [← Category.assoc]
  have hpoint : ambientPoint P g h ≫
      pullback.lift (matrix₃ ℂ n ≫ (GrpObj.inv (X := GLOver ℂ n)).left)
        (flagProjection ℂ n) (by
          rw [Category.assoc, Over.w]
          exact matrix₃_toSpec ℂ n) =
      pullback.lift
        (GLScheme.point ℂ n (glPointOfMatrix ℂ
          ((h⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
          ((Matrix.isUnit_iff_isUnit_det _).mp (h⁻¹).isUnit)))
        (FlagScheme.ofRingFlag ℂ P)
        ((glPoint_toSpec h⁻¹).trans (flagPoint_toSpec P).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        ambientPoint_matrix₃, glSchemePoint_inv, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ambientPoint_flagProjection,
        pullback.lift_snd]
  rw [hpoint, action_glPointOfMatrix]

end SchubertIntersections.AlgebraicIncidence
