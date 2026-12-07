import SchubertSandwich.FlagVarieties.Foundations.Schemes.LocalQuotientFactor

/-!
# Factors specified on a pullback open cover

This formulation accepts local factors between the pullbacks to
the domains of an arbitrary scheme open cover. It produces the same
unique global factor, and recovers every local factor by pullback.
-/

noncomputable section

namespace FlagVarieties.Foundations.ModuleSheafGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v

variable {X : Scheme.{u}} {S M N : X.Modules}
  (C : X.OpenCover.{v}) (q : S ⟶ M) (r : S ⟶ N)
  (t : ∀ i : C.I₀,
    (Scheme.Modules.pullback (C.f i)).obj M ⟶
      (Scheme.Modules.pullback (C.f i)).obj N)
  (ht : ∀ i : C.I₀,
    (Scheme.Modules.pullback (C.f i)).map q ≫ t i =
      (Scheme.Modules.pullback (C.f i)).map r)

include C t ht

/-- A map with local factorizations through a quotient vanishes on the quotient kernel. -/
theorem localPullbackFactors.kernel_comp_eq_zero : kernel.ι q ≫ r = 0 := by
  apply hom_ext_of_pullbackCover C
  intro i
  rw [Functor.map_comp, ← ht i, ← Category.assoc, ← Functor.map_comp,
    kernel.condition]
  simp

variable [Epi q]

/-- The factorization `M ⟶ N` of `r` through the epimorphism `q`; it exists because it exists
locally on the cover `C`. -/
def localPullbackQuotientFactor : M ⟶ N :=
  Abelian.epiDesc q r (localPullbackFactors.kernel_comp_eq_zero C q r t ht)

/-- The factor descended from local pullback factorizations recovers the given source map. -/
@[reassoc]
theorem localPullbackQuotientFactor_source :
    q ≫ localPullbackQuotientFactor C q r t ht = r :=
  Abelian.comp_epiDesc _ _ _


end FlagVarieties.Foundations.ModuleSheafGluing
