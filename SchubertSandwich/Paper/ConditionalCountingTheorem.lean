import SchubertSandwich.Paper.ConditionalCountConclusion
import SchubertSandwich.Paper.ConditionalUniformTargetSelection
import SchubertSandwich.Paper.ShnpTargetSelection

/-! # Exact counting under Zimand's hypothesis or SH(NP,1)

Theorem 1.9. Either hypothesis gives the polynomial-time regular target selector, by
Proposition 6.7 under Zimand's circuit hardness hypothesis and by Proposition A.1 under
Korten and Santhanam's SH(NP,1). The selector gives the exact count and its consequences.
-/

namespace Sandwich

open RelativizedClasses Schubert StrongHardness

/-- Zimand's circuit hardness hypothesis gives the polynomial-time regular target selector. -/
theorem conditionalTargetSelection : ConditionalTargetSelection :=
  conditionalTargetSelection_of_index conditionalTargetIndex

/-- The exact counting, completeness, and parsimonious reduction under Zimand's hypothesis. -/
theorem zimandSchubert : ZimandSchubert :=
  fun h => zimandSchubertConclusion_of_targets (conditionalTargetSelection h)

/-- The conditional counting theorem under Zimand's circuit hardness hypothesis or SH(NP,1). -/
def ConditionalSchubert : Prop :=
  ZimandCircuit ∨ StrongHardnessNP → ZimandSchubertConclusion

/-- Theorem 1.9: under Zimand's circuit hardness hypothesis or SH(NP,1), the exact counting,
completeness, and parsimonious reduction. -/
theorem conditionalSchubert : ConditionalSchubert := fun h =>
  zimandSchubertConclusion_of_targets (h.elim conditionalTargetSelection shnpTargetSelection)

end Sandwich
