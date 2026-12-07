import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedMorphismQuotient

/-!
# Affine-morphism classification by coordinate quotients

For every coefficient algebra, incoming morphisms to the glued chart
scheme over the base correspond to finite-projective
coordinate quotients. Both inverse identities are proved. The universal
quotient sheaf is constructed in `Schemes/SelectedUniversalQuotient.lean`, and
families over arbitrary schemes are classified in
`Schemes/GlobalLocallyFreeQuotient.lean`.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

open AlgebraicGeometry CategoryTheory

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {n d : ℕ}

/-- Recover the finite-projective quotient from any incoming affine map over the base. -/
def quotientOfSelectedMorphism
    (F : Spec (CommRingCat.of A) ⟶ selectedChartScheme R n d)
    (hF : F ≫ selectedChartSchemeToSpec R n d =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    Module.Grassmannian A (Fin n → A) d :=
  (selectedMorphismFiniteCover F hF).quotient

/-- The recovered quotient gives exactly the original scheme morphism. -/
theorem SelectedQuotientMorphism.quotientOfSelectedMorphism
    (F : Spec (CommRingCat.of A) ⟶ selectedChartScheme R n d)
    (hF : F ≫ selectedChartSchemeToSpec R n d =
      Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    selectedQuotientMorphism R (quotientOfSelectedMorphism F hF) = F :=
  (selectedMorphismFiniteCover F hF).quotient_morphism


end FlagVarieties.Foundations.QuotientCharts
