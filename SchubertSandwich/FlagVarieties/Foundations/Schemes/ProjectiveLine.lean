import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import SchubertSandwich.FlagVarieties.Foundations.Schemes.ProjectiveLineAlgebra

/-!
# The projective line and morphisms from a framed quotient

The target is the scheme `Proj R[X₀,X₁]` with its standard grading.
A unimodular ordered pair of global sections evaluates `X₀` and `X₁` and
therefore defines a scheme morphism through Mathlib's `fromOfGlobalSections`.
The order is the order of the two inputs to the quotient; no dualization or
coordinate swap is inserted. Global coprimality is an explicit premise: generation of a
trivial quotient sheaf on a nonaffine scheme does not by itself give
Bézout coefficients in the ring of global sections.

The affine-local passage from a framed quotient to such a pair is
`Schemes/QuotientPairOpenFrames.lean` and `Schemes/QuotientPairScheme.lean`;
invariance under a common unit is `Schemes/ProjectiveLineCompatibility.lean`,
and the morphism attached to a quotient line sheaf, independent of the
frame cover, is `Schemes/QuotientLineSheafGlobal.lean`.
-/

noncomputable section

namespace FlagVarieties.Foundations.ProjectiveLine

open AlgebraicGeometry CategoryTheory

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line `Proj R[X₀,X₁]`. -/
abbrev scheme : Scheme.{u} := Proj (grading R)


/-- The structure morphism to the coefficient-ring spectrum. -/
def toSpec : scheme R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (grading R) ≫ Spec.map (CommRingCat.ofHom (constants R))

variable {R} {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤)) (δ ε : Γ(X, ⊤))

/-- A framed unimodular quotient pair defines a scheme morphism. -/
def fromPair (h : IsCoprime δ ε) : X ⟶ scheme R :=
  Proj.fromOfGlobalSections (grading R) (evaluation φ δ ε)
    (map_irrelevant_eq_top φ δ ε h)


/-- The ordered-pair morphism lies over the given map on coefficients. -/
@[reassoc] theorem fromPair_toSpec (h : IsCoprime δ ε) :
    fromPair φ δ ε h ≫ toSpec R =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [toSpec, ← Category.assoc, fromPair,
    Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 2
  ext r
  exact evaluation_C φ δ ε r

end FlagVarieties.Foundations.ProjectiveLine
