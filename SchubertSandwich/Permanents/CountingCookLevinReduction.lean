import SchubertSandwich.Permanents.CountingCookLevinEncoding
import SchubertSandwich.RelativizedClasses.Metric

/-!
# Metric hardness of bounded CNF counting

The parsimonious Cook-Levin query's exact binary answer is the original machine-defined witness
count.
-/

namespace Permanents

open RelativizedClasses

/-- Bounded CNF counting is hard for the machine-defined counting class under metric reductions. -/
theorem boundedCNFCount_metric_hard : MetricSharpPHard boundedCNFCount := by
  intro f hf
  obtain ⟨query, hquery, hcount⟩ := sharpP_parsimonious_boundedCNF hf
  exact ⟨MetricReduction.single query hquery hcount⟩

end Permanents
