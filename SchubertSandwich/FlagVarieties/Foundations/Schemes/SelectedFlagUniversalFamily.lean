import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedFlagUniversalChart
import SchubertSandwich.FlagVarieties.Foundations.Schemes.LocalQuotientFactorPullback
import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientFlagFamilyInitial
import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientFlagFamilyEndpoints

/-!
# The universal quotient-sheaf flag on the glued incidence scheme

The adjacent morphisms descend from the matrix factors on the open
incidence charts. Their compatibility follows from the global quotient epis.
The universal quotient family has the prescribed ranks and endpoint identifications.
-/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [CommRing R] (n : ℕ)

/-- Descend the adjacent chart factors through the common-source epi. -/
def selectedFlagUniversalTransition (j : Fin n) :
    selectedFlagUniversalTarget R n j.castSucc ⟶ selectedFlagUniversalTarget R n j.succ :=
  ModuleSheafGluing.localPullbackQuotientFactor (selectedFlagChartGlueData R n).openCover
    (selectedFlagUniversalQuotient R n j.castSucc) (selectedFlagUniversalQuotient R n j.succ)
    (fun a => selectedFlagUniversalChartTransition R a.down j)
    (fun a => SelectedFlag.universalChartTransition_pullback_source R a.down j)

/-- The universal flag transition factors the next quotient through the preceding quotient. -/
@[reassoc]
theorem selectedFlagUniversalTransition_source (j : Fin n) :
    selectedFlagUniversalQuotient R n j.castSucc ≫ selectedFlagUniversalTransition R n j =
      selectedFlagUniversalQuotient R n j.succ :=
  ModuleSheafGluing.localPullbackQuotientFactor_source _ _ _ _ _


/-- The universal complete quotient flag, with all adjacent maps derived. -/
def selectedFlagUniversalFamily : QuotientFlagFamily (selectedFlagChartScheme R n) n where
  target := selectedFlagUniversalTarget R n
  quotient := selectedFlagUniversalQuotient R n
  quotient_epi := selectedFlagUniversalQuotient_epi R n
  local_frames := selectedFlagUniversalTarget_local_frames R n
  transition := selectedFlagUniversalTransition R n
  transition_source := selectedFlagUniversalTransition_source R n

/-- The initial universal flag quotient map is an isomorphism. -/
theorem SelectedFlag.universalQuotient_initial_isIso :
    IsIso (selectedFlagUniversalQuotient R n 0) :=
  (selectedFlagUniversalFamily R n).initial_quotient_isIso

/-- The final universal flag quotient target is zero. -/
theorem selectedFlagUniversalTarget_last_isZero :
    IsZero (selectedFlagUniversalTarget R n (Fin.last n)) :=
  (selectedFlagUniversalFamily R n).last_target_isZero

end FlagVarieties.Foundations.QuotientCharts
