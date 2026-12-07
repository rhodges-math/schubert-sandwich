import SchubertSandwich.FlagVarieties.Foundations.Schemes.FiniteSeparatedDetection
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedFlagGlobalFaithfulness
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedChartSeparated

/-!
# Separatedness of the original complete flag scheme

The original quotient Grassmannian projections jointly detect morphisms
from every scheme, without reducedness hypotheses. Their targets are
separated. Hence their product embeds the original flag scheme as a
monomorphism into a separated scheme, proving separatedness itself.
-/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] (n : ℕ)

/-- The selected flag chart scheme is separated. -/
instance selectedFlagChartScheme_isSeparated :
    (selectedFlagChartScheme R n).IsSeparated :=
  separated_of_finite_jointly_mono
    (fun j : Fin (n+1) => selectedChartScheme R n (n-j.val))
    (selectedFlagChartSchemeStep R n)
    (fun _ F G h => SelectedFlag.morphism_eq_of_projections_eq R F G h)

/-- The structure morphism of the selected flag chart scheme is separated. -/
instance SelectedFlag.chartSchemeToSpec_isSeparated :
    IsSeparated (selectedFlagChartSchemeToSpec R n) := inferInstance

end FlagVarieties.Foundations.QuotientCharts
