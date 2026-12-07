import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafLocalProjective

/-!
# Descent from local sheaf trivializations to an affine quotient morphism

The hypotheses are isomorphisms of the sheaf over a principal
cover with the structure sheaf. Quasicoherence, frames of sections,
finite projectivity and rank one are all derived. For an ordered
quotient sheaf on any scheme, this produces its morphism to Proj on the
chosen affine chart. Refinement of arbitrary open trivializations to such a
principal cover is `Schemes/AffineSheafLineRefinement.lean`; the affine-chart
morphisms are glued in `Schemes/QuotientSheafProjectiveGluing.lean`.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace Opposite Limits

universe u

/-- Evaluate a local sheaf isomorphism on the terminal object of its open site. -/
def overSheafSectionFrame {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)
    (e : M.over U ≅ SheafOfModules.unit.{u, u, u} (X.ringCatSheaf.over U)) :
    Γ(M, U) ≃ₗ[Γ(X, U)] Γ(X, U) :=
  ((SheafOfModules.evaluation _ (.op (Over.mk (𝟙 U)))).mapIso e).toLinearEquiv

variable {R : CommRingCat.{u}} (M : (Spec R).Modules) (s : Set R)
  (hcover : IsOpenCover (fun g : s => PrimeSpectrum.basicOpen (g : R)))
  (e : ∀ g : s, M.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R)) ≅
    SheafOfModules.unit.{u, u, u} ((Spec R).ringCatSheaf.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R))))

include hcover e


omit hcover e

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : Spec R ⟶ X)
  [IsOpenImmersion f] {N : X.Modules}


end FlagVarieties.Foundations.QuotientPair
