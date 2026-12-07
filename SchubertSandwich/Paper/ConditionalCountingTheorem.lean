import SchubertSandwich.Paper.ConditionalCountConclusion
import SchubertSandwich.Paper.ConditionalUniformTargetSelection

/-! # Exact counting under Zimand's hardness hypothesis -/

namespace Sandwich

open RelativizedClasses Schubert

/-- Zimand's circuit hardness hypothesis gives the polynomial-time regular target selector. -/
theorem conditionalTargetSelection : ConditionalTargetSelection :=
  conditionalTargetSelection_of_index conditionalTargetIndex

/-- The exact counting, completeness, and parsimonious reduction of Theorem 1.9. -/
theorem zimandSchubert : ZimandSchubert :=
  fun h => zimandSchubertConclusion_of_targets (conditionalTargetSelection h)

end Sandwich
