import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Length bounds from level crossings

For each partition, integrate the count of open level intervals crossed by
the successive path values. The intermediate value theorem bounds that count
by the number of times the path attains each level.
-/

namespace RealAlgebraicSets

open MeasureTheory Set
open scoped ENNReal

private theorem exists_between_of_mem_levelInterval {f : ℝ → ℝ} {a b level : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hlevel : level ∈ uIoo (f a) (f b)) :
    ∃ t ∈ Ioo a b, f t = level := by
  have hne : f a ≠ level ∧ f b ≠ level := by
    rcases le_total (f a) (f b) with h | h
    · rw [uIoo_of_le h] at hlevel
      exact ⟨hlevel.1.ne, hlevel.2.ne'⟩
    · rw [uIoo_comm (f a) (f b), uIoo_of_le h] at hlevel
      exact ⟨hlevel.2.ne', hlevel.1.ne⟩
  have hm : level ∈ uIcc (f a) (f b) := ⟨hlevel.1.le, hlevel.2.le⟩
  have hf' : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hf' hm
  rw [uIcc_of_le hab] at ht
  exact ⟨t, ⟨ht.1.lt_of_ne fun h => hne.1 (h ▸ hft),
    ht.2.lt_of_ne fun h => hne.2 (h ▸ hft)⟩, hft⟩

private theorem partition_crossings_le {f : ℝ → ℝ} {a b level : ℝ}
    (hf : ContinuousOn f (Icc a b)) (n : ℕ) {u : ℕ → ℝ}
    (hu : Monotone u) (hus : ∀ i, u i ∈ Icc a b) {hits : ℕ}
    (hhits : ENat.card {t : ℝ // t ∈ Icc a b ∧ f t = level} ≤ hits) :
    (∑ i ∈ Finset.range n, (uIoo (f (u i)) (f (u (i + 1)))).indicator
      (1 : ℝ → ℝ≥0∞) level) ≤ (hits : ℝ≥0∞) := by
  classical
  let crossing := (Finset.range n).filter (fun i => level ∈ uIoo (f (u i)) (f (u (i + 1))))
  have hex (i : crossing) : ∃ t ∈ Ioo (u i.val) (u (i.val + 1)), f t = level := by
    have hsub : Icc (u i.val) (u (i.val + 1)) ⊆ Icc a b :=
      Icc_subset_Icc_left (hus i.val).1 |>.trans (Icc_subset_Icc_right (hus (i.val + 1)).2)
    exact exists_between_of_mem_levelInterval (hu (Nat.le_succ _)) (hf.mono hsub)
      (Finset.mem_filter.mp i.property).2
  choose t ht hft using hex
  let hit (i : crossing) : {t : ℝ // t ∈ Icc a b ∧ f t = level} :=
    ⟨t i, ⟨(hus i.val).1.trans (ht i).1.le, (ht i).2.le.trans (hus (i.val + 1)).2⟩, hft i⟩
  have hinj : Function.Injective hit := by
    intro i j hij
    apply Subtype.ext
    apply le_antisymm
    · by_contra! hji
      exact ((ht j).2.trans_le (hu (Nat.succ_le_of_lt hji))).trans (ht i).1
        |>.ne (congrArg Subtype.val hij).symm
    · by_contra! hij'
      exact ((ht i).2.trans_le (hu (Nat.succ_le_of_lt hij'))).trans (ht j).1
        |>.ne (congrArg Subtype.val hij)
  have hc := (ENat.card_le_card_of_injective hinj).trans hhits
  have hn : crossing.card ≤ hits := by simpa using hc
  have hs :
      (∑ i ∈ Finset.range n, (uIoo (f (u i)) (f (u (i + 1)))).indicator
        (1 : ℝ → ℝ≥0∞) level) = (crossing.card : ℝ≥0∞) := by
    simp [crossing, Set.indicator]
  rw [hs]
  exact Nat.cast_le.mpr hn

/-- The variation of a bounded continuous real path is at most the length
of its value interval times an almost-everywhere bound on its level fibers. -/
theorem eVariationOn_le_of_level_fibers {f : ℝ → ℝ} {a b lo hi : ℝ} {hits : ℕ}
    (hf : ContinuousOn f (Icc a b)) (himage : MapsTo f (Icc a b) (Icc lo hi))
    (hfibers : ∀ᵐ level : ℝ ∂volume,
      ENat.card {t : ℝ // t ∈ Icc a b ∧ f t = level} ≤ hits) :
    eVariationOn f (Icc a b) ≤ (hits : ℝ≥0∞) * ENNReal.ofReal (hi - lo) := by
  classical
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  let cross (i : ℕ) : ℝ → ℝ≥0∞ :=
    (uIoo (f (u i)) (f (u (i + 1)))).indicator (1 : ℝ → ℝ≥0∞)
  have hcross (i : ℕ) : Measurable (cross i) :=
    measurable_const.indicator measurableSet_Ioo
  have hpartition :
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) =
        ∫⁻ level : ℝ, ∑ i ∈ Finset.range n, cross i level := by
    rw [lintegral_finsetSum _ (fun i _ => hcross i)]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ∫⁻ (level : ℝ), (uIoo (f (u i)) (f (u (i + 1)))).indicator 1 level
    have hs : MeasurableSet (uIoo (f (u i)) (f (u (i + 1)))) := measurableSet_Ioo
    rw [lintegral_indicator_one hs, Real.volume_uIoo, edist_dist,
      Real.dist_eq]
  have hbox : Measurable ((Icc lo hi).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Icc
  rw [hpartition]
  calc
    _ ≤ ∫⁻ level : ℝ, (hits : ℝ≥0∞) * (Icc lo hi).indicator 1 level := by
      apply lintegral_mono_ae
      filter_upwards [hfibers] with level hlevel
      by_cases hmem : level ∈ Icc lo hi
      · simpa [Set.indicator_of_mem hmem, cross] using
          partition_crossings_le hf n hu hus hlevel
      · have hz (i : ℕ) : cross i level = 0 := by
          apply Set.indicator_of_notMem
          intro hbetween
          apply hmem
          exact ⟨(le_min (himage (hus i)).1 (himage (hus (i + 1))).1).trans hbetween.1.le,
            hbetween.2.le.trans (max_le (himage (hus i)).2 (himage (hus (i + 1))).2)⟩
        simp [hz]
    _ = _ := by
      rw [lintegral_const_mul _ hbox,
        lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]

end RealAlgebraicSets
