import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-! # Weighted variation bounds along paths

The change of a quantity whose speed is bounded by a weighted sum of
coordinate speeds is bounded by the same weighted sum of coordinate
variations.
-/

namespace RealAlgebraicSets

open Filter Set
open scoped BigOperators Topology

private theorem endpoint_le_of_right_increase {H : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn H (Icc a b))
    (hnext : ∀ t ∈ Ioo a b, ∀ᶠ u in 𝓝[>] t, H t < H u) :
    H a ≤ H b := by
  by_contra! h
  have : NeBot (𝓝[Ioo a b] a) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  have htend := (hcont a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self
  obtain ⟨c, hcb, hc⟩ := ((htend.eventually (Ioi_mem_nhds h)).and
    eventually_mem_nhdsWithin).exists
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1.le
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨c, le_rfl, hc.2.le⟩ (hcont.mono hsub)
  have htb : t < b := ht.2.lt_of_ne fun heq =>
    hcb.not_ge (heq ▸ hmax ⟨le_rfl, hc.2.le⟩)
  have hta : a < t := hc.1.trans_le ht.1
  have hu : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t b := Ioo_mem_nhdsGT htb
  obtain ⟨u, htu, hue⟩ := ((hnext t ⟨hta, htb⟩).and hu).exists
  exact htu.not_ge (hmax ⟨ht.1.trans hue.1.le, hue.2.le⟩)

private theorem sub_endpoints_le_weighted_variation {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (weight : ι → ℝ) {a b : ℝ}
    (hab : a < b) (hw : ∀ i, 0 ≤ weight i)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hbv : ∀ i, BoundedVariationOn (f i) (Icc a b))
    (hdf : ∀ i, DifferentiableOn ℝ (f i) (Ioo a b))
    (hdg : DifferentiableOn ℝ g (Ioo a b))
    (hbound : ∀ t ∈ Ioo a b, deriv g t ≤ ∑ i, weight i * |deriv (f i) t|) :
    g b - g a ≤ ∑ i, weight i * (eVariationOn (f i) (Icc a b)).toReal := by
  let V (i : ι) := variationOnFromTo (f i) (Icc a b) a
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hV (i : ι) : ContinuousOn (V i) (Icc a b) :=
    fun _ ht => ((hbv i).continuousWithinAt_variationOnFromTo_iff ha ht).mpr (hf i _ ht)
  have hVa (i : ι) : V i a = 0 := variationOnFromTo.self _ _ _
  have hVb (i : ι) : V i b = (eVariationOn (f i) (Icc a b)).toReal := by
    simp [V, variationOnFromTo.eq_of_le _ _ hab.le]
  by_contra! h
  let total := ∑ i, weight i * (eVariationOn (f i) (Icc a b)).toReal
  let ε := (g b - g a - total) / (2 * (b - a))
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  let H (t : ℝ) := (∑ i, weight i * V i t) - g t + ε * t
  have hH : ContinuousOn H (Icc a b) :=
    ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hV i)).sub hg).add
      (continuousOn_const.mul continuousOn_id)
  have hnext (t : ℝ) (ht : t ∈ Ioo a b) : ∀ᶠ u in 𝓝[>] t, H t < H u := by
    have hdom : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hds (i : ι) : Tendsto (slope (f i) t) (𝓝[>] t) (𝓝 (deriv (f i) t)) :=
      ((hdf i).hasDerivAt hdom).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
    have hdgs : Tendsto (slope g t) (𝓝[>] t) (𝓝 (deriv g t)) :=
      (hdg.hasDerivAt hdom).tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)
    let R (u : ℝ) := (∑ i, weight i * |slope (f i) t u|) - slope g t u + ε
    have hR : Tendsto R (𝓝[>] t)
        (𝓝 ((∑ i, weight i * |deriv (f i) t|) - deriv g t + ε)) :=
      ((tendsto_finsetSum _ fun i _ =>
        tendsto_const_nhds.mul ((continuous_abs.tendsto _).comp (hds i))).sub hdgs).add
        tendsto_const_nhds
    have hRpos : ∀ᶠ u in 𝓝[>] t, 0 < R u :=
      hR.eventually (Ioi_mem_nhds (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hbound t ht)) hε))
    filter_upwards [hRpos, Ioo_mem_nhdsGT ht.2] with u hpos hu
    have hΔ : 0 < u - t := sub_pos.mpr hu.1
    have hVu (i : ι) : |f i u - f i t| ≤ V i u - V i t :=
      variationOnFromTo.abs_sub_le_sub_of_le (hbv i).locallyBoundedVariationOn ha
        (Ioo_subset_Icc_self ht) ⟨ht.1.le.trans hu.1.le, hu.2.le⟩ hu.1.le
    have hsum : (∑ i, weight i * |f i u - f i t|) ≤
        ∑ i, weight i * (V i u - V i t) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hVu i) (hw i)
    have hstep := mul_pos hpos hΔ
    simp only [R, add_mul, sub_mul, Finset.sum_mul, slope_def_field, abs_div, abs_of_pos hΔ,
      mul_assoc, div_mul_cancel₀ _ hΔ.ne'] at hstep
    simp only [mul_sub, Finset.sum_sub_distrib] at hsum
    dsimp only [H]
    linarith
  have hHends := endpoint_le_of_right_increase hab hH hnext
  have heq : ε * (b - a) = (g b - g a - total) / 2 := by
    dsimp [ε]
    field_simp [(sub_pos.mpr hab).ne']
  simp only [H, hVa, hVb, mul_zero, Finset.sum_const_zero] at hHends
  change (∑ i, weight i * (eVariationOn (f i) (Icc a b)).toReal) < g b - g a at h
  dsimp only [total] at heq
  linarith

/-- A speed inequality on the interior of an interval bounds the absolute
endpoint displacement by the weighted variations of the coordinates. -/
theorem abs_sub_endpoints_le_weighted_variation {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (weight : ι → ℝ) {a b : ℝ}
    (hab : a < b) (hw : ∀ i, 0 ≤ weight i)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hbv : ∀ i, BoundedVariationOn (f i) (Icc a b))
    (hdf : ∀ i, DifferentiableOn ℝ (f i) (Ioo a b))
    (hdg : DifferentiableOn ℝ g (Ioo a b))
    (hbound : ∀ t ∈ Ioo a b, |deriv g t| ≤ ∑ i, weight i * |deriv (f i) t|) :
    |g b - g a| ≤ ∑ i, weight i * (eVariationOn (f i) (Icc a b)).toReal := by
  apply abs_le.mpr
  constructor
  · have hn := sub_endpoints_le_weighted_variation f (fun t => -g t) weight
      hab hw hf hg.neg hbv hdf hdg.neg
      (fun t ht => by
        change deriv (-g) t ≤ _
        rw [deriv.neg]
        exact (neg_le_abs _).trans (hbound t ht))
    linarith
  · exact sub_endpoints_le_weighted_variation f g weight hab hw hf hg hbv hdf hdg
      (fun t ht => (le_abs_self _).trans (hbound t ht))

end RealAlgebraicSets
