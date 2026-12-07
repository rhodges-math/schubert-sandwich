import SchubertSandwich.SchubertIntersections.RegularFunctions
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# From analytic flag points to Zariski points

Regular-function evaluation is continuous on complex invertible matrices.
The coordinate flag quotient then proves continuity from analytic flags to
their underlying points of the flag scheme. This compares the two topologies
in the needed direction without identifying them.

## Main results

* `continuous_glSchemePoint` gives continuity to the general linear scheme.
* `continuous_flagSchemePoint` gives continuity to the flag scheme.
* `isClosed_preimage_flagScheme` pulls algebraic closed loci back to analytic flags.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry CategoryTheory FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

variable {R : Type} [CommRing R] [Algebra R ℂ]

/-- The prime ideal obtained by evaluating regular functions varies Zariski continuously. -/
theorem continuous_glPrime (n : ℕ) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      PrimeSpectrum.comap
        (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
          ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)).toRingHom
        (⊥ : PrimeSpectrum ℂ)) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨f, rfl⟩
  have heq : (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      PrimeSpectrum.comap
        (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
          ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)).toRingHom
        (⊥ : PrimeSpectrum ℂ)) ⁻¹'
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (GLCoord R n))) =
      {g : Matrix.GeneralLinearGroup (Fin n) ℂ |
        glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) f ≠ 0} := by
    ext g
    change (¬ _ ∈ (⊥ : Ideal ℂ)) ↔ _
    rw [Ideal.mem_bot]
    rfl
  rw [heq]
  exact isOpen_ne.preimage (continuous_glPointOfMatrix_apply f)

/-- The underlying scheme point of a complex invertible matrix varies continuously. -/
theorem continuous_glSchemePoint (n : ℕ) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      GLScheme.point R n (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) (IsLocalRing.closedPoint ℂ)) := by
  change Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
    (TauCeti.GeneralLinear.groupSchemeSpecIso R n).inv
      (PrimeSpectrum.comap
        (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
          ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)).toRingHom
        (IsLocalRing.closedPoint ℂ)))
  have h := (TauCeti.GeneralLinear.groupSchemeSpecIso R n).inv.continuous.comp
    (continuous_glPrime (R := R) n)
  have hpoint : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [hpoint]
  apply h.congr
  intro g
  rfl

/-- The scheme orbit map evaluates to the existing coordinate matrix flag. -/
theorem orbitMap_glPointOfMatrix {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    GLScheme.point R n (glPointOfMatrix R (g : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) ≫ FlagScheme.orbitMap R n =
      FlagScheme.ofRingFlag R (matrixFlag (g : Matrix (Fin n) (Fin n) ℂ)
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) := by
  rw [FlagScheme.orbitMap_point]
  congr 1
  apply Foundations.RingFlag.ext
  intro j
  rw [FlagScheme.orbitMap_point_step, matrixFlag_step, pointMatrix_glPointOfMatrix,
    stdSpan, Submodule.map_span, Set.image_image]
  congr 1
  apply Set.image_congr
  intro i _
  simp only [Matrix.toLin'_apply, Pi.basisFun_apply,
    Matrix.mulVec_single_one]

/-- The analytic coordinate flag maps continuously to its underlying Zariski scheme point. -/
theorem continuous_flagSchemePoint (n : ℕ) :
    Continuous (fun P : CoordinateFlag ℂ n =>
      FlagScheme.ofRingFlag R P (IsLocalRing.closedPoint ℂ)) := by
  apply (isQuotientMap_matrixFlag n).continuous_iff.mpr
  have h := (FlagScheme.orbitMap R n).continuous.comp (continuous_glSchemePoint (R := R) n)
  apply h.congr
  intro g
  exact congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme R n =>
    f (IsLocalRing.closedPoint ℂ)) (orbitMap_glPointOfMatrix (R := R) g)

/-- A Zariski closed flag-scheme locus pulls back to a closed locus of analytic flags. -/
theorem isClosed_preimage_flagScheme {n : ℕ} {Z : Set (FlagScheme R n)}
    (hZ : IsClosed Z) :
    IsClosed {P : CoordinateFlag ℂ n |
      FlagScheme.ofRingFlag R P (IsLocalRing.closedPoint ℂ) ∈ Z} :=
  hZ.preimage (continuous_flagSchemePoint n)

end SchubertIntersections
