import SchubertSandwich.CompactIncidence.UnitaryChartJacobian
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The local invariant measure of the unitary pair chart

The positive Jacobian density on the coordinate box gives a measure on its
open unitary range. Change of variables gives compatibility on translated
overlaps.
-/

noncomputable section

namespace CompactIncidence

open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {n : ℕ}
local notation "Coord" => (Fin (2 * (n * n)) → ℝ)

/-- The Jacobian-weighted measure on the open unitary chart. -/
def unitaryLocalMeasure (hn : 0 < n) : Measure (UnitaryPair n) :=
  Measure.map (positiveUnitaryChart hn) <|
    Measure.comap (Subtype.val : targetBox n → Coord)
      (volume.withDensity fun x => ENNReal.ofReal (unitaryChartJacobian x))

/-- A measurable set is locally measured by integrating the density on the
corresponding subset of the open box. -/
theorem unitaryLocalMeasure_apply (hn : 0 < n) (S : Set (UnitaryPair n)) (hS : MeasurableSet S) :
    unitaryLocalMeasure hn S =
      ∫⁻ x in (Subtype.val : targetBox n → Coord) '' (positiveUnitaryChart hn ⁻¹' S),
        ENNReal.ofReal (unitaryChartJacobian x) := by
  let hB := (isOpen_targetBox n).measurableSet
  have hP : MeasurableSet (positiveUnitaryChart hn ⁻¹' S) :=
    hS.preimage (continuous_positiveUnitaryChart hn).measurable
  unfold unitaryLocalMeasure
  rw [map_apply (continuous_positiveUnitaryChart hn).measurable hS, comap_subtype_coe_apply hB,
    withDensity_apply _ ((MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr hP)]

/-- A translate of a measurable set is measurable. -/
theorem measurableSet_image_left_translate (G : UnitaryPair n) {S : Set (UnitaryPair n)}
    (hS : MeasurableSet S) : MeasurableSet ((fun U : UnitaryPair n => G * U) '' S) :=
  ((Homeomorph.mulLeft G).measurableEmbedding.measurableSet_image).mpr hS

private theorem leftTransition_image_chart_preimage (hn : 0 < n) (G : UnitaryPair n)
    {S : Set (UnitaryPair n)} (hS : S ⊆ range (positiveUnitaryChart hn))
    (hG : (fun U : UnitaryPair n => G * U) '' S ⊆ range (positiveUnitaryChart hn)) :
    leftUnitaryTransition G ''
      ((Subtype.val : targetBox n → Coord) '' (positiveUnitaryChart hn ⁻¹' S)) =
      (Subtype.val : targetBox n → Coord) ''
        (positiveUnitaryChart hn ⁻¹' ((fun U : UnitaryPair n => G * U) '' S)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hOverlap : x.val ∈ leftUnitaryOverlap hn G :=
      (mem_leftUnitaryOverlap hn G).mpr ⟨x.property, hG ⟨_, hx, rfl⟩⟩
    obtain ⟨hy, hc, _⟩ := leftUnitaryTransition_overlap hn G hOverlap
    refine ⟨⟨_, hy⟩, ?_, rfl⟩
    change positiveUnitaryChart hn _ ∈ (fun U : UnitaryPair n => G * U) '' S
    rw [hc]
    exact ⟨positiveUnitaryChart hn x, hx, rfl⟩
  · rintro ⟨y, ⟨U, hU, hUy⟩, rfl⟩
    obtain ⟨x, hx⟩ := hS hU
    refine ⟨x.val, ⟨x, ?_, rfl⟩, ?_⟩
    · change positiveUnitaryChart hn x ∈ S
      exact hx.symm ▸ hU
    · change G * U = positiveUnitaryChart hn y at hUy
      rw [leftUnitaryTransition_chart hn G x, hx, hUy, coords_positiveUnitaryChart]

/-- Left translation preserves the local measure for subsets of a chart overlap. -/
theorem unitaryLocalMeasure_image_left (hn : 0 < n) (G : UnitaryPair n)
    {S : Set (UnitaryPair n)} (hS : MeasurableSet S)
    (hsource : S ⊆ range (positiveUnitaryChart hn))
    (htarget : (fun U : UnitaryPair n => G * U) '' S ⊆ range (positiveUnitaryChart hn)) :
    unitaryLocalMeasure hn ((fun U : UnitaryPair n => G * U) '' S) = unitaryLocalMeasure hn S := by
  let A := (Subtype.val : targetBox n → Coord) '' (positiveUnitaryChart hn ⁻¹' S)
  have hB := (isOpen_targetBox n).measurableSet
  have hA : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr
      (hS.preimage (continuous_positiveUnitaryChart hn).measurable)
  have hsub : A ⊆ leftUnitaryOverlap hn G := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_leftUnitaryOverlap hn G).mpr ⟨x.property, htarget ⟨_, hx, rfl⟩⟩
  have hderiv : ∀ x ∈ A,
      HasFDerivWithinAt (leftUnitaryTransition G) (fderiv ℝ (leftUnitaryTransition G) x) A x := by
    intro x hx
    have hbox := ((mem_leftUnitaryOverlap hn G).mp (hsub hx)).choose
    have hdiff : DifferentiableAt ℝ (leftUnitaryTransition G) x :=
      ((contDiffOn_leftUnitaryTransition hn G).differentiableOn (by simp) x hbox).differentiableAt
        ((isOpen_targetBox n).mem_nhds hbox)
    exact hdiff.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn (leftUnitaryTransition G) A := by
    intro a ha b hb hab
    rw [← leftUnitaryTransition_inverse hn G (hsub ha),
      ← leftUnitaryTransition_inverse hn G (hsub hb), hab]
  rw [unitaryLocalMeasure_apply hn _ (measurableSet_image_left_translate G hS),
    unitaryLocalMeasure_apply hn _ hS,
    ← leftTransition_image_chart_preimage hn G hsource htarget]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hderiv hinj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hA] with x hx
  obtain ⟨hy, _, _⟩ := leftUnitaryTransition_overlap hn G (hsub hx)
  rw [unitaryChartJacobian_transition hn G (hsub hx),
    ENNReal.ofReal_mul (unitaryChartJacobian_pos hn hy).le,
    mul_comm]

end CompactIncidence
