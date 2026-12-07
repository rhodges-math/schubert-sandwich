import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafSections
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Affine presentations of quotient sheaves on a scheme

Restriction of an epimorphism of quasicoherent sheaves to an affine open is surjective on
sections. The restriction and tilde isomorphisms associate an ordered module quotient pair
to every quotient of the two-generator free sheaf.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace Opposite

universe u

/-- An epimorphism has surjective sections on each affine open. -/
theorem affineOpen_app_surjective {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (q : M ⟶ N) [Epi q]
    (U : X.Opens) (hU : IsAffineOpen U) : Function.Surjective (q.app U) := by
  have h := sheafGlobalMap_surjective ((Scheme.Modules.restrictFunctor hU.fromSpec).map q)
  change Function.Surjective (q.app (hU.fromSpec ''ᵁ ⊤)) at h
  have heq : hU.fromSpec ''ᵁ ⊤ = U :=
    (Scheme.Hom.image_top_eq_opensRange hU.fromSpec).trans hU.opensRange_fromSpec
  exact heq ▸ h


variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f]


/-- The ordered index type, lifted to the universe of the scheme. -/
abbrev QuotientPairIndex : Type u := ULift.{u} (Fin 2)


/-- The trivial rank-two sheaf, with two ordered summands. -/
abbrev orderedFreeSheaf (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) QuotientPairIndex.{u}


variable {L : X.Modules}


end FlagVarieties.Foundations.QuotientPair
