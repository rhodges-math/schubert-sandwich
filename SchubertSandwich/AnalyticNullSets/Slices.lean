import SchubertSandwich.AnalyticNullSets.OneVariable
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Prod

/-! # Null zero sets from analytic sections

Fubini's theorem reduces nullity on a product to analytic functions of one variable.
A single section detects the exceptional parameters where a line can vanish identically.
-/

namespace AnalyticNullSets

open Set MeasureTheory

/-- A null section and nonzero analytic line sections give a null product zero set. -/
theorem zeroSet_prod_null {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {f : E × ℝ → ℝ} {s : Set E} {interval : Set ℝ} {t₀ : ℝ}
    (hanalytic : ∀ x ∈ s, AnalyticOnNhd ℝ (fun t => f (x, t)) interval)
    (hconnected : IsPreconnected interval) (ht₀ : t₀ ∈ interval)
    (hmeasurable : MeasurableSet {p : E × ℝ | p.1 ∈ s ∧ p.2 ∈ interval ∧ f p = 0})
    (hsection : μ {x | x ∈ s ∧ f (x, t₀) = 0} = 0) :
    (μ.prod volume) {p : E × ℝ | p.1 ∈ s ∧ p.2 ∈ interval ∧ f p = 0} = 0 := by
  have hae : ∀ᵐ x ∂μ, x ∉ {x | x ∈ s ∧ f (x, t₀) = 0} := by
    rw [ae_iff]
    simpa only [Set.mem_ofPred_eq, not_not] using hsection
  apply MeasureTheory.Measure.measure_prod_null_of_ae_null hmeasurable
  filter_upwards [hae] with x hx
  by_cases hxs : x ∈ s
  · have hnonzero : f (x, t₀) ≠ 0 := fun hzero => hx ⟨hxs, hzero⟩
    have hline := volume_zeroSet (hanalytic x hxs) hconnected ⟨t₀, ht₀, hnonzero⟩
    simpa only [Set.preimage_ofPred_eq, hxs, true_and, Pi.zero_apply] using hline
  · simp only [Set.preimage_ofPred_eq, hxs, false_and, Set.ofPred_false,
      measure_empty, Pi.zero_apply]

/-- Analytic functions on a closed product satisfy the section criterion for null zero sets. -/
theorem analytic_zeroSet_closed_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {f : E × ℝ → ℝ} {s : Set E} {interval : Set ℝ} {t₀ : ℝ}
    (hf : AnalyticOnNhd ℝ f (s ×ˢ interval)) (hs : IsClosed s)
    (hinterval : IsClosed interval) (hconnected : IsPreconnected interval)
    (ht₀ : t₀ ∈ interval) (hsection : μ {x | x ∈ s ∧ f (x, t₀) = 0} = 0) :
    (μ.prod volume) {p : E × ℝ | p.1 ∈ s ∧ p.2 ∈ interval ∧ f p = 0} = 0 := by
  apply zeroSet_prod_null μ (interval := interval) (t₀ := t₀) _ hconnected ht₀ _ hsection
  · intro x hx t ht
    exact (hf (x, t) ⟨hx, ht⟩).comp (analyticAt_const.prod analyticAt_id)
  · have hclosed := hf.continuousOn.preimage_isClosed_of_isClosed
      (hs.prod hinterval) (isClosed_singleton (x := (0 : ℝ)))
    convert hclosed.measurableSet using 1
    ext p
    change (p.1 ∈ s ∧ p.2 ∈ interval ∧ f p = 0) ↔
      (p.1 ∈ s ∧ p.2 ∈ interval) ∧ f p = 0
    exact and_assoc.symm

end AnalyticNullSets
