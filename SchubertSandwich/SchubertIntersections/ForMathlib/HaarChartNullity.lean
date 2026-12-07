import Mathlib.MeasureTheory.Group.Measure

/-! # Detecting invariant null sets by translated coordinate measures

Fubini exchanges a nonzero coordinate measure with an invariant group measure.
If every translated coordinate map misses a measurable set almost everywhere,
that set is null for the invariant measure. No chart Jacobian or density
comparison between Haar measure and coordinate volume is needed.
-/

namespace SchubertIntersections

open MeasureTheory MeasureTheory.Measure Filter

/-- A measurable set missed almost everywhere by every right translate of
a measurable coordinate map is null for any left-invariant s-finite measure. -/
theorem measure_zero_of_translated_chart_ae
    {G α : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace α]
    [MeasurableMul₂ G]
    (μ : Measure G) (ν : Measure α) [SFinite μ] [SFinite ν]
    [IsMulLeftInvariant μ] (hν : ν ≠ 0)
    {f : α → G} (hf : Measurable f) {s : Set G} (hs : MeasurableSet s)
    (hnull : ∀ g : G, ∀ᵐ a ∂ν, f a * g ∉ s) : μ s = 0 := by
  have hmeas : MeasurableSet {p : G × α | f p.2 * p.1 ∉ s} :=
    (hs.preimage ((hf.comp measurable_snd).mul measurable_fst)).compl
  have hswap : ∀ᵐ a ∂ν, ∀ᵐ g ∂μ, f a * g ∉ s :=
    (ae_ae_comm hmeas).mp (Eventually.of_forall hnull)
  have : (ae ν).NeBot := ae_neBot.mpr hν
  obtain ⟨a, ha⟩ := hswap.exists
  have havoid : ∀ᵐ g ∂μ, g ∉ s := (eventually_mul_left_iff μ (f a)).mp ha
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using havoid

end SchubertIntersections
