import SchubertSandwich.SchubertIntersections.IncidencePoints
import SchubertSandwich.SchubertIntersections.ForMathlib.ClosedPointImage
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex fibers of the algebraic incidence projection

The algebraic incidence support has exactly the analytic flag conditions.
Its image over a specified complex pair of matrices is therefore equivalent
to nonemptiness of the corresponding analytic intersection.

## Main results

* `ambientPoint_mem_incidenceIdeal_support` identifies the incidence support.
* `pairPoint_mem_range_projection_iff` identifies its parameter image on complex points.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties

/-- Algebraic incidence equations at a complex point are exactly the analytic flag conditions. -/
theorem ambientPoint_mem_incidenceIdeal_support {n : ℕ}
    (I₁ I₂ I₃ : (FlagScheme ℂ n).IdealSheafData) (P : CoordinateFlag ℂ n)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ambientPoint P g h (IsLocalRing.closedPoint ℂ) ∈ (incidenceIdeal I₁ I₂ I₃).support ↔
      (P, (g, h)) ∈ threeFlagIncidence (flagIdealSet I₁) (flagIdealSet I₂) (flagIdealSet I₃) := by
  rw [mem_incidenceIdeal_support]
  have hflag : flagProjection ℂ n (ambientPoint P g h (IsLocalRing.closedPoint ℂ)) =
      FlagScheme.ofRingFlag ℂ P (IsLocalRing.closedPoint ℂ) :=
    congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme ℂ n =>
      f (IsLocalRing.closedPoint ℂ)) (ambientPoint_flagProjection P g h)
  have h₂ := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme ℂ n =>
    f (IsLocalRing.closedPoint ℂ)) (ambientPoint_translated₂ P g h)
  have h₃ := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ FlagScheme ℂ n =>
    f (IsLocalRing.closedPoint ℂ)) (ambientPoint_translated₃ P g h)
  change translated₂ ℂ n (ambientPoint P g h (IsLocalRing.closedPoint ℂ)) = _ at h₂
  change translated₃ ℂ n (ambientPoint P g h (IsLocalRing.closedPoint ℂ)) = _ at h₃
  rw [hflag, h₂, h₃]
  rfl

/-- A complex pair lies in the projection of an ambient closed subscheme exactly when some
complex flag lies in that closed subscheme above the pair. -/
theorem subschemeProjection.mem_range_iff {n : ℕ}
    (I : (ambient ℂ n).IdealSheafData)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pairPoint g h (IsLocalRing.closedPoint ℂ) ∈
      Set.range (I.subschemeι ≫ parameters ℂ n) ↔
      ∃ P : CoordinateFlag ℂ n,
        ambientPoint P g h (IsLocalRing.closedPoint ℂ) ∈ I.support := by
  constructor
  · intro himage
    obtain ⟨x, _, hx⟩ := exists_point_lift_of_mem_range
      ((I.subschemeι ≫ parameters ℂ n) ≫ pairToSpec ℂ n) (pairToSpec ℂ n)
      (I.subschemeι ≫ parameters ℂ n) rfl (pairPoint g h) (pairPoint_toSpec g h) himage
    let t := x ≫ I.subschemeι
    have hparameters : t ≫ parameters ℂ n = pairPoint g h := by
      simpa only [t, Category.assoc] using hx
    have hflagToSpec : (t ≫ flagProjection ℂ n) ≫ FlagScheme.toSpec ℂ n = 𝟙 _ := by
      calc
        (t ≫ flagProjection ℂ n) ≫ FlagScheme.toSpec ℂ n =
            (t ≫ parameters ℂ n) ≫ pairToSpec ℂ n := by
          rw [Category.assoc, Category.assoc]
          exact congrArg (fun f => t ≫ f)
            (pullback.condition (f := FlagScheme.toSpec ℂ n) (g := pairToSpec ℂ n))
        _ = _ := by rw [hparameters, pairPoint_toSpec]
    obtain ⟨P, hP⟩ := FlagScheme.exists_eq_ofRingFlag (t ≫ flagProjection ℂ n)
      (by simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
        using hflagToSpec)
    have ht : t = ambientPoint P g h := by
      apply pullback.hom_ext
      · rw [ambientPoint_flagProjection]
        exact hP.symm
      · rw [ambientPoint_parameters]
        exact hparameters
    have hmem : t (IsLocalRing.closedPoint ℂ) ∈ I.support := by
      change t (IsLocalRing.closedPoint ℂ) ∈
        (I.support : Set (ambient ℂ n))
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x (IsLocalRing.closedPoint ℂ), rfl⟩
    rw [ht] at hmem
    exact ⟨P, hmem⟩
  · rintro ⟨P, hP⟩
    have hmem := hP
    change ambientPoint P g h (IsLocalRing.closedPoint ℂ) ∈
      (I.support : Set (ambient ℂ n)) at hmem
    rw [← Scheme.IdealSheafData.range_subschemeι] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ?_⟩
    change parameters ℂ n (I.subschemeι a) = _
    rw [ha]
    exact congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ pairScheme ℂ n =>
      f (IsLocalRing.closedPoint ℂ)) (ambientPoint_parameters P g h)

/-- A complex matrix pair lies in the algebraic projection image exactly when its flag
intersection is nonempty. -/
theorem pairPoint_mem_range_projection_iff {n : ℕ}
    (I₁ I₂ I₃ : (FlagScheme ℂ n).IdealSheafData)
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pairPoint g h (IsLocalRing.closedPoint ℂ) ∈ Set.range (projection I₁ I₂ I₃) ↔
      ∃ P : CoordinateFlag ℂ n,
        (P, (g, h)) ∈ threeFlagIncidence (flagIdealSet I₁) (flagIdealSet I₂) (flagIdealSet I₃) :=
  (subschemeProjection.mem_range_iff (incidenceIdeal I₁ I₂ I₃) g h).trans
    (exists_congr fun P => ambientPoint_mem_incidenceIdeal_support I₁ I₂ I₃ P g h)

end SchubertIntersections.AlgebraicIncidence
