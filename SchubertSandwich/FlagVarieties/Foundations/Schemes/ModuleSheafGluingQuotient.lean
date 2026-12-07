import SchubertSandwich.FlagVarieties.Foundations.Schemes.ModuleSheafGluingOverlap
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# Gluing common-source quotient module sheaves

Local module sheaves and epimorphisms from one global source glue along
commuting overlap isomorphisms. The resulting global quotient restricts to
the local targets and recovers their quotient maps.
-/

noncomputable section

namespace FlagVarieties.Foundations.ModuleSheafGluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable {X : Scheme.{u}} {I : Type u} (E : X.Modules) (U : I → X.Opens)
  (Q : ∀ i, (U i).toScheme.Modules) (q : ∀ i, E.restrict (U i).ι ⟶ Q i)

/-- The constructed global module sheaf: the image of the canonical
common-source map to the product of chart pushforwards. -/
def gluedModule : X.Modules :=
  quotientImage E (chartPushforward U Q) (chartAdjoint E U Q q)

/-- The global quotient of the given source sheaf. -/
def gluedQuotient : E ⟶ gluedModule E U Q q :=
  quotientMap E (chartPushforward U Q) (chartAdjoint E U Q q)

/-- The quotient map obtained by gluing local epimorphic quotients is epimorphic. -/
instance gluedQuotient_epi : Epi (gluedQuotient E U Q q) := by
  exact quotientMap_epi E (chartPushforward U Q) (chartAdjoint E U Q q)

variable [∀ i, Epi (q i)] (h : Compatible E U Q q)

/-- The restriction of the constructed module is isomorphic to the
original local module, by overlap compatibility and the restriction counit. -/
def gluedChartIso (i : I) : (gluedModule E U Q q).restrict (U i).ι ≅ Q i :=
  localIso E (chartPushforward U Q) (chartAdjoint E U Q q) (U i) i
    (compatible_kernel E U Q q h i) ≪≫
      (Scheme.Modules.restrictFunctorAdjCounitIso (U i).ι).app (Q i)

/-- The local comparison recovers the original quotient, on the
restriction of the original source. -/
@[reassoc (attr := simp)]
theorem gluedQuotient_chart (i : I) :
    (Scheme.Modules.restrictFunctor (U i).ι).map (gluedQuotient E U Q q) ≫
      (gluedChartIso E U Q q h i).hom = q i := by
  let c : (chartPushforward U Q i).restrict (U i).ι ⟶ Q i :=
    (Scheme.Modules.restrictAdjunction (U i).ι).counit.app (Q i)
  change (Scheme.Modules.restrictFunctor (U i).ι).map
      (quotientMap E (chartPushforward U Q) (chartAdjoint E U Q q)) ≫
    localComponent E (chartPushforward U Q) (chartAdjoint E U Q q) (U i) i ≫ c = q i
  have hf := restrict_quotientMap_component E (chartPushforward U Q)
    (chartAdjoint E U Q q) (U i) i
  have hc : (Scheme.Modules.restrictFunctor (U i).ι).map
      (chartAdjoint E U Q q i) ≫ c = q i := chartAdjoint_counit E U Q q i
  have hpost := congrArg (fun k : E.restrict (U i).ι ⟶
      (chartPushforward U Q i).restrict (U i).ι => k ≫ c) hf
  exact (Category.assoc _ _ _).symm.trans (hpost.trans hc)


include h


end FlagVarieties.Foundations.ModuleSheafGluing
