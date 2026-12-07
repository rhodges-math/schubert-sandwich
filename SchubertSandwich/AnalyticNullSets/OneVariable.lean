import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! # Zero sets in one real variable

A nonzero analytic function on a connected set has a discrete, countable zero set.
Consequently that zero set is null for every measure with null singletons.
-/

namespace AnalyticNullSets

open Set Filter MeasureTheory

/-- A nonzero real-analytic function on a preconnected set has a discrete zero set. -/
theorem discrete_zeroSet {f : ℝ → ℝ} {s : Set ℝ} (hf : AnalyticOnNhd ℝ f s)
    (hconnected : IsPreconnected s) (hnonzero : ∃ x ∈ s, f x ≠ 0) :
    IsDiscrete {x | x ∈ s ∧ f x = 0} := by
  have hnot : ¬ EqOn f 0 s := by
    rintro hzero
    obtain ⟨x, hx, hfx⟩ := hnonzero
    exact hfx (hzero hx)
  have hcod : {x | f x ≠ 0} ∈ codiscreteWithin s :=
    (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hconnected).resolve_left hnot
  have heq : s \ {x | f x ≠ 0} = {x | x ∈ s ∧ f x = 0} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_not]
  apply isDiscrete_iff_discreteTopology.mpr
  apply discreteTopology_of_noAccPts
  intro x hx
  simpa only [heq] using (mem_codiscreteWithin_accPt.mp hcod) x hx.1

/-- A nonzero real-analytic function on a preconnected set has countably many zeros. -/
theorem countable_zeroSet {f : ℝ → ℝ} {s : Set ℝ} (hf : AnalyticOnNhd ℝ f s)
    (hconnected : IsPreconnected s) (hnonzero : ∃ x ∈ s, f x ≠ 0) :
    {x | x ∈ s ∧ f x = 0}.Countable :=
  (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (discrete_zeroSet hf hconnected hnonzero)

/-- Zeros of a nonzero real-analytic function are null for any measure with null singletons. -/
theorem measure_zero_zeroSet {f : ℝ → ℝ} {s : Set ℝ} (hf : AnalyticOnNhd ℝ f s)
    (hconnected : IsPreconnected s) (hnonzero : ∃ x ∈ s, f x ≠ 0)
    (μ : Measure ℝ) [NullSingletonClass μ] :
    μ {x | x ∈ s ∧ f x = 0} = 0 :=
  (countable_zeroSet hf hconnected hnonzero).measure_zero μ

/-- The one-dimensional Lebesgue measure of a nonzero analytic function's zero set is zero. -/
theorem volume_zeroSet {f : ℝ → ℝ} {s : Set ℝ} (hf : AnalyticOnNhd ℝ f s)
    (hconnected : IsPreconnected s) (hnonzero : ∃ x ∈ s, f x ≠ 0) :
    volume {x | x ∈ s ∧ f x = 0} = 0 :=
  measure_zero_zeroSet hf hconnected hnonzero volume

end AnalyticNullSets
