import SchubertSandwich.FlagVarieties.Foundations.Schemes.ModuleSheafOpenCoverEquality

/-!
# Descent of factor maps through a quotient on an open cover

Local factorizations of two maps from one sheaf force the second map to
annihilate the kernel of the first. An epimorphic first map therefore gives
a unique global factor in the abelian category of module sheaves. Common
source equations and local epimorphisms force compatibility of the factors.
-/

noncomputable section

namespace FlagVarieties.Foundations.ModuleSheafGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v

variable {X : Scheme.{u}} {S M N : X.Modules}
  (C : X.OpenCover.{v}) (q : S ⟶ M) (r : S ⟶ N)
  (t : ∀ i : C.I₀,
    (Scheme.Modules.restrictFunctor (C.f i)).obj M ⟶
      (Scheme.Modules.restrictFunctor (C.f i)).obj N)
  (ht : ∀ i : C.I₀,
    (Scheme.Modules.restrictFunctor (C.f i)).map q ≫ t i =
      (Scheme.Modules.restrictFunctor (C.f i)).map r)

include C t ht

/-- The local factors prove that the second global map kills the
categorical kernel of the first. -/
theorem kernel_comp_eq_zero_of_local_factors : kernel.ι q ≫ r = 0 := by
  apply hom_ext_of_openCover C
  intro i
  rw [Functor.map_comp, ← ht i, ← Category.assoc, ← Functor.map_comp,
    kernel.condition]
  simp

variable [Epi q]

/-- The canonical global factor forced by the local source equations. -/
def localQuotientFactor : M ⟶ N :=
  Abelian.epiDesc q r (kernel_comp_eq_zero_of_local_factors C q r t ht)

/-- The descended factor composes with the quotient map to recover the original source map. -/
@[reassoc]
theorem localQuotientFactor_source : q ≫ localQuotientFactor C q r t ht = r :=
  Abelian.comp_epiDesc _ _ _


end FlagVarieties.Foundations.ModuleSheafGluing
