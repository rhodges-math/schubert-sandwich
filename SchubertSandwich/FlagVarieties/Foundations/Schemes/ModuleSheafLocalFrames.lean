import SchubertSandwich.FlagVarieties.Foundations.Schemes.ModuleSheafGluingRestriction
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedUniversalChart
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Local frames yield locally free, finite-type module sheaves

Frames on open subschemes are transported to the over site and used to build
Mathlib's local generator data. Thus local freeness and finite type are the
library properties of the sheaf, not separate predicates on charts.
-/

noncomputable section

namespace FlagVarieties.Foundations.ModuleSheafGluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open FlagVarieties.Foundations.QuotientCharts

universe u

variable {X : Scheme.{u}}

/-- The labelled free sheaf restricts to the same labelled free sheaf on the over site. -/
def coordinateOverFreeIso (U : X.Opens) (d : ℕ) :
    (coordinateFreeSheaf X d).over U ≅
      SheafOfModules.free (R := X.ringCatSheaf.over U) (CoordinateIndex.{u} d) := by
  let F := SheafOfModules.overFunctor.{u} X.ringCatSheaf U
  have : PreservesColimitsOfSize.{u, u} F := by
    dsimp [F, SheafOfModules.overFunctor]
    infer_instance
  exact (SheafOfModules.mapFreeIso F (CoordinateIndex.{u} d) (Iso.refl _)).symm

/-- Convert an open-subscheme frame to a frame on the equivalent over site. -/
def coordinateOverFrame (M : X.Modules) (U : X.Opens) (d : ℕ)
    (e : M.restrict U.ι ≅ coordinateFreeSheaf U.toScheme d) :
    M.over U ≅ SheafOfModules.free (R := X.ringCatSheaf.over U) (CoordinateIndex.{u} d) :=
  restrictionIsoToOver U (e ≪≫ (coordinateRestrictFreeIso U.ι d).symm) ≪≫
    coordinateOverFreeIso U d

variable {I : Type u} (M : X.Modules) (U : I → X.Opens) (d : ℕ)
  (hcover : ∀ x : X, ∃ i, x ∈ U i)
  (frame : ∀ i, M.restrict (U i).ι ≅ coordinateFreeSheaf (U i).toScheme d)


include hcover frame


end FlagVarieties.Foundations.ModuleSheafGluing
