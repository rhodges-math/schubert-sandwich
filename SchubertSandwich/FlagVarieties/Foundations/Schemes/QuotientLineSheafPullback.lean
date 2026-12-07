import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientLineSheafGlobal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# Pullbacks of ordered quotient line sheaves

The pulled-back quotient uses Mathlib's sheaf pullback functor
and canonical coproduct comparison. Local line frames pull back
through the canonical restriction and composition isomorphisms.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Preimage of opens is final, since it sends the terminal open to the terminal open. -/
instance quotientPullbackOpens_final : (Opens.map f.base).Final where
  out V := by
    let T : StructuredArrow V (Opens.map f.base) :=
      StructuredArrow.mk (Y := ⊤) (homOfLE (by simp))
    let (i : StructuredArrow V (Opens.map f.base)) : Unique (i ⟶ T) :=
      ⟨⟨StructuredArrow.homMk (homOfLE le_top)⟩,
        fun _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    exact isConnected_of_isTerminal _ (CategoryTheory.Limits.IsTerminal.ofUnique T)

/-- The canonical unit-sheaf comparison for the sheaf pullback. -/
def quotientPullbackUnitIso :
    (Scheme.Modules.pullback f).obj (unitSheaf X) ≅ unitSheaf Y := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact @asIso (SheafOfModules.{u} Y.ringCatSheaf) _ _ _
    (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom)
    (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (F := Opens.map f.base) f.toRingCatSheafHom)

/-- The canonical pullback comparison fixes each of the two original summand labels. -/
def quotientPullbackFreeIso :
    (Scheme.Modules.pullback f).obj (orderedFreeSheaf X) ≅ orderedFreeSheaf Y := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom QuotientPairIndex.{u}

/--
The canonical pullback isomorphism carries each ordered free generator to the corresponding
generator.
-/
@[reassoc] theorem quotientPullbackFreeIso_generator (i : QuotientPairIndex.{u}) :
    (Scheme.Modules.pullback f).map (orderedFreeInclusion X i) ≫
        (quotientPullbackFreeIso f).hom =
      (quotientPullbackUnitIso f).hom ≫ orderedFreeInclusion Y i := by
  let : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom i


end FlagVarieties.Foundations.QuotientPair
