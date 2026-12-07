import SchubertSandwich.SchubertIntersections.SchubertRankMinors
import SchubertSandwich.SchubertIntersections.SchubertLoci
import SchubertSandwich.SchubertIntersections.MatrixSchemePoints
import SchubertSandwich.SchubertIntersections.ForMathlib.ClosedPointImage
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Evaluating the Schubert pullback equations

A complex flag on a closed flag-scheme locus lifts to a rational point of its
closed subscheme. Its matrix representative then lifts to the scheme-theoretic
pullback in the general linear group, where the pullback ideal vanishes.

## Main results

* `glPoint_eval_eq_zero_of_mem_ideal` evaluates arbitrary pullback equations.
* `schubert_minor_eq_zero` gives the southwest rank minors on Schubert points.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

/-- Every pullback equation vanishes on a matrix whose flag point factors through the locus. -/
theorem glPoint_eval_eq_zero_of_factor {R : Type} [CommRing R] [Algebra R ℂ] {n : ℕ}
    (I : (FlagScheme R n).IdealSheafData) (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (a : Spec (CommRingCat.of ℂ) ⟶ I.subscheme)
    (ha : a ≫ I.subschemeι = FlagScheme.ofRingFlag R
      (matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)))
    {x : GLCoord R n} (hx : x ∈ preimageIdeal R n I) :
    glPointOfMatrix R g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) x = 0 := by
  let k := glPointOfMatrix R g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  let l := pullback.lift (GLScheme.point R n k) a
    ((orbitMap_glPointOfMatrix g).trans ha.symm)
  have hl : l ≫ pullback.fst (FlagScheme.orbitMap R n) I.subschemeι =
      GLScheme.point R n k := pullback.lift_fst _ _ _
  have hxzero : (pullback.fst (FlagScheme.orbitMap R n) I.subschemeι).appTop
      (glCoordToGlobal R n x) = 0 := by
    have h := hx
    rw [preimageIdeal, Ideal.mem_comap, Scheme.IdealSheafData.comap,
      Scheme.Hom.ker_apply] at h
    exact h
  have hzero : (GLScheme.point R n k).appTop (glCoordToGlobal R n x) = 0 := by
    rw [← hl, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hxzero, map_zero]
  rw [point_appTop_glCoordToGlobal] at hzero
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.injective
    (hzero.trans (map_zero _).symm)

/-- Every pullback equation vanishes on a matrix representative of a complex flag in the locus. -/
theorem glPoint_eval_eq_zero_of_mem_ideal {n : ℕ}
    (I : (FlagScheme ℂ n).IdealSheafData) (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hflag : matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) ∈ flagIdealSet I)
    {x : GLCoord ℂ n} (hx : x ∈ preimageIdeal ℂ n I) :
    glPointOfMatrix ℂ (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) x = 0 := by
  let P := matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  let y := FlagScheme.ofRingFlag ℂ P
  have himage : y (IsLocalRing.closedPoint ℂ) ∈ Set.range I.subschemeι := by
    change y (IsLocalRing.closedPoint ℂ) ∈ (I.support : Set (FlagScheme ℂ n)) at hflag
    rwa [← Scheme.IdealSheafData.range_subschemeι] at hflag
  have hy : y ≫ FlagScheme.toSpec ℂ n = 𝟙 _ := by
    simp only [y, FlagScheme.ofRingFlag_toSpec, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨a, _, ha⟩ := exists_point_lift_of_mem_range
    (I.subschemeι ≫ FlagScheme.toSpec ℂ n) (FlagScheme.toSpec ℂ n)
    I.subschemeι rfl y hy himage
  exact glPoint_eval_eq_zero_of_factor I g a ha hx

/-- Oversized southwest minors vanish on every complex Schubert flag representative. -/
theorem schubert_minor_eq_zero {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hflag : matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) ∈ schubertSet w)
    {p q : Fin n} {I J : Fin (Schubert.FinPermutation.bruhatRank w p q + 1) → Fin n}
    (hI : ∀ a, q ≤ I a) (hJ : ∀ b, J b ≤ p) :
    ((g : Matrix (Fin n) (Fin n) ℂ).submatrix I J).det = 0 := by
  rw [← coordinateMinor_eval (R := ℂ) (g : Matrix (Fin n) (Fin n) ℂ)
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)]
  exact glPoint_eval_eq_zero_of_mem_ideal (schubertVariety ℂ n w) g hflag
    (schubertPreimageIdeal.coordinateMinor_mem ℂ w hI hJ)

end SchubertIntersections
