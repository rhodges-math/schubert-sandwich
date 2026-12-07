import SchubertSandwich.Paper.IntervalSchubertReduction
import SchubertSandwich.Paper.RestrictedSchubertCounting
import SchubertSandwich.Permanents.ValiantHardness
import SchubertSandwich.Permanents.AllocationIntervalReduction
import SchubertSandwich.Permanents.SATAllocationCounting
import SchubertSandwich.RelativizedClasses.MetricTuring

/-! # Exact counting hardness through capacity-two interval allocations

One interval query recovers the zero-one permanent, and the interval-to-Monk construction
uses one Schubert query in the required domain. The restricted count is a polynomial witness count.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings Permanents RelativizedClasses
open scoped Classical

/-- One Monk-domain query computes the zero-one permanent; unrestricted Schubert is
metric-hard and the restricted Schubert count is metric-complete. -/
theorem exactCountingHardness :
    (∃ r : MetricReduction perm01 schubert, r.QueryIn NonadjacentSchubertCode) ∧
      MetricSharpPHard schubert ∧ MetricSharpPComplete schubertNonadj := by
  let restricted := permanentAllocationMetricReduction.comp intervalSchubertMetricReduction
  let unrestricted := permanentAllocationMetricReduction.comp intervalSchubertMetric
  have hquery : unrestricted.QueryIn NonadjacentSchubertCode :=
    permanentAllocationMetricReduction.comp_queryIn intervalSchubertMetric
      intervalSchubertQuery_nonadjacent
  have hhard : MetricSharpPHard schubert :=
    fun f hf => MetricReduces.trans (perm01_metric_hard f hf) ⟨unrestricted⟩
  have hrestricted : MetricSharpPHard schubertNonadj :=
    fun f hf => MetricReduces.trans (perm01_metric_hard f hf) ⟨restricted⟩
  exact ⟨⟨unrestricted, hquery⟩, hhard, restrictedSchubertSharpP_spec.1, hrestricted⟩

/-- Interval permanents are polynomial witness counts and both the interval and Monk counts
are Turing-hard, with polynomial binary answer bounds. -/
theorem intervalTuringHardness_spec :
    intervalPerm01 ∈ SharpP ∧ TuringSharpPHard intervalPerm01 ∧
      TuringSharpPHard schubertNonadj := by
  have hinterval : MetricSharpPHard intervalPerm01 :=
    fun f hf => MetricReduces.trans (perm01_metric_hard f hf) ⟨permanentAllocationMetricReduction⟩
  exact ⟨intervalPerm01_mem_SharpP,
    hinterval.turingHard (sharpP_polynomialCountOutput intervalPerm01_mem_SharpP),
    exactCountingHardness.2.2.2.turingHard
      (sharpP_polynomialCountOutput restrictedSchubertSharpP_spec.1)⟩

end Sandwich
