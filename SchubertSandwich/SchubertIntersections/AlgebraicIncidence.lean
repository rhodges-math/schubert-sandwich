import SchubertSandwich.FlagVarieties.Flag.Proper
import SchubertSandwich.FlagVarieties.Schubert.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Algebraic translated flag incidence

Two general linear group parameters act inversely on a universal flag.
Pulling back three ideal sheaves defines a closed incidence subscheme.
Its parameter projection is proper by properness of the flag scheme.

## Main definitions

* `pairScheme` is the scheme of two translating matrices.
* `ambient` is the product of the flag scheme with the parameter scheme.
* `incidenceIdeal` cuts out membership in the fixed and two translated loci.
* `projection` maps that incidence scheme to its translating parameters.

## Main results

* `isProper_projection` gives properness for every three closed flag subschemes.
* `isClosed_range_projection` gives a Zariski closed parameter image.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Two independently translating matrices over the base ring. -/
abbrev pairScheme : Scheme.{u} := pullback (GLOver R n).hom (GLOver R n).hom

/-- The structure map of the translating-pair scheme. -/
abbrev pairToSpec : pairScheme R n ⟶ Spec (CommRingCat.of R) :=
  pullback.fst _ _ ≫ (GLOver R n).hom

/-- A universal flag and a pair of translating matrices. -/
abbrev ambient : Scheme.{u} := pullback (FlagScheme.toSpec R n) (pairToSpec R n)

/-- The universal flag projection. -/
abbrev flagProjection : ambient R n ⟶ FlagScheme R n := pullback.fst _ _

/-- The translating-parameter projection. -/
abbrev parameters : ambient R n ⟶ pairScheme R n := pullback.snd _ _

/-- The first translating matrix in the ambient incidence space. -/
abbrev matrix₂ : ambient R n ⟶ GLScheme R n := parameters R n ≫ pullback.fst _ _

/-- The second translating matrix in the ambient incidence space. -/
abbrev matrix₃ : ambient R n ⟶ GLScheme R n := parameters R n ≫ pullback.snd _ _

/-- The first ambient matrix and the universal flag have the same scalar structure map. -/
theorem matrix₂_toSpec :
    matrix₂ R n ≫ (GLOver R n).hom = flagProjection R n ≫ FlagScheme.toSpec R n := by
  simpa only [matrix₂, parameters, flagProjection, pairToSpec, Category.assoc] using
    (pullback.condition (f := FlagScheme.toSpec R n) (g := pairToSpec R n)).symm

/-- The second ambient matrix and the universal flag have the same scalar structure map. -/
theorem matrix₃_toSpec :
    matrix₃ R n ≫ (GLOver R n).hom = flagProjection R n ≫ FlagScheme.toSpec R n := by
  calc
    matrix₃ R n ≫ (GLOver R n).hom = matrix₂ R n ≫ (GLOver R n).hom := by
      simp only [matrix₃, matrix₂, Category.assoc]
      rw [← pullback.condition]
    _ = _ := matrix₂_toSpec R n

/-- The universal flag transported by the inverse of the first translating matrix. -/
def translated₂ : ambient R n ⟶ FlagScheme R n :=
  pullback.lift (matrix₂ R n ≫ (GrpObj.inv (X := GLOver R n)).left)
    (flagProjection R n) (by
      rw [Category.assoc, Over.w]
      exact matrix₂_toSpec R n) ≫ FlagScheme.action R n

/-- The universal flag transported by the inverse of the second translating matrix. -/
def translated₃ : ambient R n ⟶ FlagScheme R n :=
  pullback.lift (matrix₃ R n ≫ (GrpObj.inv (X := GLOver R n)).left)
    (flagProjection R n) (by
      rw [Category.assoc, Over.w]
      exact matrix₃_toSpec R n) ≫ FlagScheme.action R n

variable {R n}

/-- Equations for one fixed flag locus and two independently translated flag loci. -/
def incidenceIdeal (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData) :
    (ambient R n).IdealSheafData :=
  I₁.comap (flagProjection R n) ⊔
    I₂.comap (translated₂ R n) ⊔ I₃.comap (translated₃ R n)

/-- The algebraic incidence scheme for three closed flag loci. -/
abbrev incidenceScheme (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData) : Scheme.{u} :=
  (incidenceIdeal I₁ I₂ I₃).subscheme

/-- Projection of the algebraic translated incidence to its translating parameters. -/
def projection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData) :
    incidenceScheme I₁ I₂ I₃ ⟶ pairScheme R n :=
  (incidenceIdeal I₁ I₂ I₃).subschemeι ≫ parameters R n

/-- Incidence equations have exactly the stated support conditions on ambient scheme points. -/
theorem mem_incidenceIdeal_support (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (x : ambient R n) :
    x ∈ (incidenceIdeal I₁ I₂ I₃).support ↔
      flagProjection R n x ∈ I₁.support ∧
        translated₂ R n x ∈ I₂.support ∧ translated₃ R n x ∈ I₃.support := by
  simp only [incidenceIdeal, Scheme.IdealSheafData.support_sup,
    Scheme.IdealSheafData.support_comap]
  change ((flagProjection R n x ∈ I₁.support ∧ translated₂ R n x ∈ I₂.support) ∧
      translated₃ R n x ∈ I₃.support) ↔ _
  exact and_assoc

/-- The algebraic incidence projection is proper over every commutative base ring. -/
instance isProper_projection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData) :
    IsProper (projection I₁ I₂ I₃) := by
  unfold projection parameters
  infer_instance

/-- The parameter image of every algebraic translated incidence is Zariski closed. -/
theorem isClosed_range_projection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData) :
    IsClosed (Set.range (projection I₁ I₂ I₃)) :=
  (projection I₁ I₂ I₃).isClosedMap.isClosed_range

end SchubertIntersections.AlgebraicIncidence
