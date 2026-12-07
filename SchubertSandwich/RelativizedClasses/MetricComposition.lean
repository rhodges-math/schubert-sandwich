import SchubertSandwich.RelativizedClasses.Metric

/-! # Composition of metric reductions

The composite makes the second query on the first query. Its postprocessor first recovers the
intermediate answer and then applies the first reduction's postprocessor.
-/

namespace RelativizedClasses

open Complexity

/-- Compose two one-query reductions, retaining the original input for both postprocessors. -/
def MetricReduction.comp {f g h : List Bool → ℕ}
    (r : MetricReduction f g) (s : MetricReduction g h) : MetricReduction f h where
  query := s.query ∘ r.query
  finish := fun wire => r.finish (pair (pairFst wire)
    (s.finish (pair (r.query (pairFst wire)) (pairSnd wire))))
  query_mem_FP := mem_FP_comp r.query_mem_FP s.query_mem_FP
  finish_mem_FP := mem_FP_comp (mem_FP_pair pairFst_mem_FP
    (mem_FP_comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP r.query_mem_FP) pairSnd_mem_FP)
      s.finish_mem_FP)) r.finish_mem_FP
  correct x := by
    simp only [pairFst_pair, pairSnd_pair, Function.comp_apply]
    rw [s.correct, r.correct]

/-- Metric reducibility is transitive. -/
theorem MetricReduces.trans {f g h : List Bool → ℕ}
    (hfg : f ≤ₘ g) (hgh : g ≤ₘ h) : f ≤ₘ h := by
  obtain ⟨r⟩ := hfg
  obtain ⟨s⟩ := hgh
  exact ⟨r.comp s⟩

/-- If the outer queries are permitted, so are the composite queries. -/
theorem MetricReduction.comp_queryIn {f g h : List Bool → ℕ}
    (r : MetricReduction f g) (s : MetricReduction g h) {language : Language}
    (hs : s.QueryIn language) : (r.comp s).QueryIn language := fun x => hs (r.query x)

/-- Metric reductions have two FP programs, exact postprocessing and transitive composition. -/
theorem metricReductions_spec :
    (∀ f g : List Bool → ℕ, f ≤ₘ g ↔
      ∃ query finish : List Bool → List Bool, query ∈ FP ∧ finish ∈ FP ∧
        ∀ x, finish (pair x ((g (query x)).bits)) = (f x).bits) ∧
    (∀ g, MetricSharpPHard g ↔ ∀ f ∈ SharpP, f ≤ₘ g) ∧
    (∀ g, MetricSharpPComplete g ↔ g ∈ SharpP ∧ MetricSharpPHard g) ∧
    (∀ f g h : List Bool → ℕ, f ≤ₘ g → g ≤ₘ h → f ≤ₘ h) := by
  refine ⟨?_, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ _ => MetricReduces.trans⟩
  intro f g
  constructor
  · rintro ⟨r⟩
    exact ⟨r.query, r.finish, r.query_mem_FP, r.finish_mem_FP, r.correct⟩
  · rintro ⟨query, finish, hquery, hfinish, hcorrect⟩
    exact ⟨⟨query, finish, hquery, hfinish, hcorrect⟩⟩


end RelativizedClasses
