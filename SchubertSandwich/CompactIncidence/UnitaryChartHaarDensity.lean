import SchubertSandwich.CompactIncidence.UnitaryChartLocalMeasure
import SchubertSandwich.CompactIncidence.LocalHaarGluing
import SchubertSandwich.CompactIncidence.UnitaryHaar

/-! # Smooth positive Haar density in unitary coordinates

The invariant local volume elements agree on overlaps. The glued measure
has finite, positive mass on the compact group, and its normalization is
the unitary Haar probability measure.
-/

noncomputable section

namespace CompactIncidence

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Matrix.Norms.Frobenius

variable {n : ℕ}
local notation "Coord" => (Fin (2 * (n * n)) → ℝ)

private def unitaryVolumeMeasure (hn : 0 < n) : Measure (UnitaryPair n) :=
  gluedLeftMeasure (unitaryLocalMeasure hn) (range (positiveUnitaryChart hn))

private theorem one_mem_positiveUnitaryChart (hn : 0 < n) :
    1 ∈ range (positiveUnitaryChart hn) :=
  ⟨⟨0, zero_mem_targetBox n⟩, positiveUnitaryChart_zero hn⟩

private theorem unitaryVolumeMeasure_apply (hn : 0 < n) (g : UnitaryPair n)
    {S : Set (UnitaryPair n)} (hS : MeasurableSet S)
    (hsub : S ⊆ (fun x : UnitaryPair n => g⁻¹ * x) ⁻¹' range (positiveUnitaryChart hn)) :
    unitaryVolumeMeasure hn S = unitaryLocalMeasure hn ((fun x : UnitaryPair n => g * x) ⁻¹' S) :=
  gluedLeftMeasure_apply (unitaryLocalMeasure hn) (isOpen_range_positiveUnitaryChart hn)
    (one_mem_positiveUnitaryChart hn) (fun g _ => unitaryLocalMeasure_image_left hn g)
    g hS hsub

private theorem unitaryVolumeMeasure_leftInvariant (hn : 0 < n) :
    IsMulLeftInvariant (unitaryVolumeMeasure hn) :=
  gluedLeftMeasure_leftInvariant (unitaryLocalMeasure hn) (isOpen_range_positiveUnitaryChart hn)
    (one_mem_positiveUnitaryChart hn) (fun g _ => unitaryLocalMeasure_image_left hn g)

private def chartRangeAbove (hn : 0 < n) (U : Set Coord) : Set (UnitaryPair n) :=
  range (positiveUnitaryChart hn) ∩ (targetCoords ∘ unitaryPairMatrices) ⁻¹' U

private theorem isOpen_chartRangeAbove (hn : 0 < n) {U : Set Coord} (hU : IsOpen U) :
    IsOpen (chartRangeAbove hn U) :=
  (isOpen_range_positiveUnitaryChart hn).inter (hU.preimage
    ((contDiff_targetCoords 0).continuous.comp continuous_unitaryPairMatrices))

private theorem chartRangeAbove_apply (hn : 0 < n) {U : Set Coord}
    (hU : IsOpen U) (hsub : U ⊆ targetBox n) :
    unitaryVolumeMeasure hn (chartRangeAbove hn U) =
      ∫⁻ x in U, ENNReal.ofReal (unitaryChartJacobian x) := by
  let S := chartRangeAbove hn U
  have hS : MeasurableSet S := (isOpen_chartRangeAbove hn hU).measurableSet
  have hss : S ⊆ (fun x : UnitaryPair n => (1 : UnitaryPair n)⁻¹ * x) ⁻¹'
      range (positiveUnitaryChart hn) := by
    intro x hx
    change (1 : UnitaryPair n)⁻¹ * x ∈ range (positiveUnitaryChart hn)
    rw [inv_one, one_mul]
    exact hx.1
  rw [unitaryVolumeMeasure_apply hn 1 hS hss]
  simp only [one_mul, preimage_id']
  rw [unitaryLocalMeasure_apply hn _ hS]
  have heq : (Subtype.val : targetBox n → Coord) '' (positiveUnitaryChart hn ⁻¹' S) = U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← coords_positiveUnitaryChart hn y]
      exact hy.2
    · intro hx
      let y : targetBox n := ⟨x, hsub hx⟩
      refine ⟨y, ⟨mem_range_self _, ?_⟩, rfl⟩
      change targetCoords (unitaryPairMatrices (positiveUnitaryChart hn y)) ∈ U
      simpa only [coords_positiveUnitaryChart hn y] using hx
  rw [heq]

private theorem unitaryVolumeMeasure_small_neighborhood (hn : 0 < n) :
    ∃ S : Set (UnitaryPair n), 1 ∈ S ∧ IsOpen S ∧
      0 < unitaryVolumeMeasure hn S ∧ unitaryVolumeMeasure hn S < ∞ := by
  let j := unitaryChartJacobian (n := n)
  have h0 := zero_mem_targetBox n
  have hj : 0 < j 0 := unitaryChartJacobian_pos hn h0
  have hcontinuous : ContinuousAt j 0 :=
    ((contDiffOn_unitaryChartJacobian hn).continuousOn 0 h0).continuousAt
      ((isOpen_targetBox n).mem_nhds h0)
  have hjopen : Ioo (j 0 / 2) (j 0 + 1) ∈ 𝓝 (j 0) := isOpen_Ioo.mem_nhds
    ⟨by linarith, by linarith⟩
  have hnear : targetBox n ∩ j ⁻¹' Ioo (j 0 / 2) (j 0 + 1) ∈ 𝓝 (0 : Coord) :=
    inter_mem ((isOpen_targetBox n).mem_nhds h0) (hcontinuous.preimage_mem_nhds hjopen)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let B : Set Coord := Metric.ball 0 r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hmeasure := chartRangeAbove_apply hn (U := B) Metric.isOpen_ball
    (hsub.trans inter_subset_left)
  refine ⟨chartRangeAbove hn B, ⟨one_mem_positiveUnitaryChart hn, ?_⟩,
    isOpen_chartRangeAbove hn Metric.isOpen_ball, ?_, ?_⟩
  · change targetCoords (unitaryPairMatrices (1 : UnitaryPair n)) ∈ Metric.ball 0 r
    change targetCoords ((1 : Matrix (Fin n) (Fin n) ℂ), (1 : Matrix (Fin n) (Fin n) ℂ)) ∈ _
    rw [targetCoords_identity]
    exact Metric.mem_ball_self hr
  · rw [hmeasure]
    have hlower : ENNReal.ofReal (j 0 / 2) * volume B ≤ ∫⁻ x in B, ENNReal.ofReal (j x) := by
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) hB] with x hx
      exact ENNReal.ofReal_le_ofReal (hsub hx).2.1.le
    exact (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < j 0 / 2)).ne'
      (Metric.measure_ball_pos volume 0 hr).ne').trans_le hlower
  · rw [hmeasure]
    have hupper : (∫⁻ x in B, ENNReal.ofReal (j x)) ≤ ENNReal.ofReal (j 0 + 1) * volume B := by
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) hB] with x hx
      exact ENNReal.ofReal_le_ofReal (hsub hx).2.2.le
    exact hupper.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

private theorem unitaryVolumeMeasure_locallyFinite (hn : 0 < n) :
    IsLocallyFiniteMeasure (unitaryVolumeMeasure hn) := by
  let μ := unitaryVolumeMeasure hn
  have : IsMulLeftInvariant μ := unitaryVolumeMeasure_leftInvariant hn
  obtain ⟨S, h1, hS, _, hfin⟩ := unitaryVolumeMeasure_small_neighborhood hn
  constructor
  intro g
  let U := ((Homeomorph.mulLeft g).symm : UnitaryPair n → UnitaryPair n) ⁻¹' S
  refine ⟨U, ?_, ?_⟩
  · have ho : IsOpen U := hS.preimage (Homeomorph.mulLeft g).symm.continuous
    apply ho.mem_nhds
    change g⁻¹ * g ∈ S
    simpa only [inv_mul_cancel] using h1
  · exact (measure_preimage_mul μ g⁻¹ S).trans_lt hfin

/-- Haar measure in the open positive chart has a strictly positive smooth
density with respect to real coordinate volume. -/
theorem positiveUnitaryChart_haarDensity (hn : 0 < n) :
    ∃ j : Coord → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) j (targetBox n) ∧
      (∀ x ∈ targetBox n, 0 < j x) ∧
      (unitaryPairHaar n).restrict (range (positiveUnitaryChart hn)) =
        Measure.map (positiveUnitaryChart hn)
          (Measure.comap (Subtype.val : targetBox n → Coord)
            (volume.withDensity fun x => ENNReal.ofReal (j x))) := by
  let μ := unitaryVolumeMeasure hn
  have : IsMulLeftInvariant μ := unitaryVolumeMeasure_leftInvariant hn
  have : IsLocallyFiniteMeasure μ := unitaryVolumeMeasure_locallyFinite hn
  let C : TopologicalSpace.PositiveCompacts (UnitaryPair n) :=
    ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have hhaar : unitaryPairHaar n = haarMeasure C := by
    symm
    exact (haarMeasure_eq_iff C (unitaryPairHaar n)).mpr measure_univ
  have hnormalized : μ = μ univ • unitaryPairHaar n := by
    rw [hhaar]
    exact haarMeasure_unique μ C
  obtain ⟨S, _, _, hpositive, _⟩ := unitaryVolumeMeasure_small_neighborhood hn
  have hpos : 0 < μ univ := hpositive.trans_le (measure_mono (subset_univ S))
  have hfinite : μ univ ≠ ∞ := measure_ne_top μ univ
  let c := (μ univ).toReal
  have hc : 0 < c := ENNReal.toReal_pos hpos.ne' hfinite
  let j := fun x : Coord => unitaryChartJacobian x / c
  refine ⟨j, (contDiffOn_unitaryChartJacobian hn).div_const c,
    fun x hx => div_pos (unitaryChartJacobian_pos hn hx) hc, ?_⟩
  apply Measure.ext
  intro T hT
  let R := range (positiveUnitaryChart hn)
  have hTR : MeasurableSet (T ∩ R) := hT.inter (isOpen_range_positiveUnitaryChart hn).measurableSet
  have hsub : T ∩ R ⊆ (fun x : UnitaryPair n => (1 : UnitaryPair n)⁻¹ * x) ⁻¹' R := by
    simpa only [inv_one, one_mul, preimage_id'] using (inter_subset_right : T ∩ R ⊆ R)
  have hlocal : μ (T ∩ R) = unitaryLocalMeasure hn (T ∩ R) := by
    simpa only [one_mul, preimage_id'] using unitaryVolumeMeasure_apply hn 1 hTR hsub
  have hpre : positiveUnitaryChart hn ⁻¹' (T ∩ R) = positiveUnitaryChart hn ⁻¹' T := by
    ext x
    simp [R]
  let A := (Subtype.val : targetBox n → Coord) '' (positiveUnitaryChart hn ⁻¹' T)
  have hB := (isOpen_targetBox n).measurableSet
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr
    (hT.preimage (continuous_positiveUnitaryChart hn).measurable)
  have hT0 : (unitaryPairHaar n) (T ∩ R) =
      (μ univ)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (unitaryChartJacobian x) := by
    have hs := congrArg (fun ν : Measure (UnitaryPair n) => ν (T ∩ R)) hnormalized
    rw [hlocal, unitaryLocalMeasure_apply hn _ hTR, hpre, Measure.smul_apply, smul_eq_mul] at hs
    rw [hs, ← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' hfinite, one_mul]
  rw [restrict_apply hT, hT0, map_apply (continuous_positiveUnitaryChart hn).measurable hT,
    comap_subtype_coe_apply hB, withDensity_apply _ hA,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpos.ne')]
  apply lintegral_congr
  intro x
  change (μ univ)⁻¹ * ENNReal.ofReal (unitaryChartJacobian x) =
    ENNReal.ofReal (unitaryChartJacobian x / c)
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_toReal hfinite, div_eq_mul_inv, mul_comm]

/-- Positivity of the local density transfers every Haar-almost-everywhere
statement to Lebesgue-almost-everywhere in the chart. -/
theorem ae_positiveUnitaryChart_of_density (hn : 0 < n)
    {P : UnitaryPair n → Prop} (h : ∀ᵐ G ∂unitaryPairHaar n, P G) :
    ∀ᵐ x : targetBox n ∂unitaryChartMeasure n, P (positiveUnitaryChart hn x) := by
  obtain ⟨E, hsub, hE, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  obtain ⟨ρ, hρ, hpositive, hhaar⟩ := positiveUnitaryChart_haarDensity hn
  let A := (Subtype.val : targetBox n → Coord) '' (positiveUnitaryChart hn ⁻¹' E)
  have hB := (isOpen_targetBox n).measurableSet
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr
    (hE.preimage (continuous_positiveUnitaryChart hn).measurable)
  have hAB : A ⊆ targetBox n := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hR : (unitaryPairHaar n).restrict (range (positiveUnitaryChart hn)) E = 0 := by
    rw [restrict_apply hE]
    exact measure_mono_null inter_subset_left hnull
  rw [hhaar, map_apply (continuous_positiveUnitaryChart hn).measurable hE,
    comap_subtype_coe_apply hB, withDensity_apply _ hA] at hR
  have hm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (volume.restrict A) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hρ.continuousOn.mono hAB)).aemeasurable hA
  have hzero := (lintegral_eq_zero_iff' hm).mp hR
  have hempty : ∀ᵐ x ∂volume.restrict A, False := by
    filter_upwards [hzero, ae_restrict_mem (μ := volume) hA] with x hx hAx
    exact (ENNReal.ofReal_pos.mpr (hpositive x (hAB hAx))).ne' hx
  rw [ae_iff] at hempty
  have hvol : volume A = 0 := by
    simpa only [not_false_eq_true, ofPred_true, restrict_apply_univ] using hempty
  have havoid : ∀ᵐ x : targetBox n ∂unitaryChartMeasure n, positiveUnitaryChart hn x ∉ E := by
    rw [ae_iff]
    simp only [not_not]
    change Measure.comap Subtype.val volume (positiveUnitaryChart hn ⁻¹' E) = 0
    exact (comap_subtype_coe_apply hB volume _).trans hvol
  filter_upwards [havoid] with x hx
  by_contra hp
  exact hx (hsub hp)

end CompactIncidence
