import SchubertSandwich.CompactIncidence.TargetIdentity
import SchubertSandwich.CompactIncidence.TargetSmoothness
import SchubertSandwich.SchubertIntersections.CompactUnitary
import SchubertSandwich.SchubertIntersections.ForMathlib.HaarChartNullity
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Unitary targets and a nonzero coordinate measure

The positive target section takes the open real box to the unitary
pair group. Lebesgue measure on that box is nonzero and finite. Translated
chart nullity therefore detects null sets of every invariant target measure.
-/

noncomputable section

namespace CompactIncidence

open MeasureTheory MeasureTheory.Measure SchubertIntersections Set
open scoped Classical Matrix.Norms.Frobenius

/-- The target group, with both central phase directions retained. -/
abbrev UnitaryPair (n : ℕ) :=
  Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin n) ℂ

/-- The positive target section, lifted to its proved unitary codomain. -/
def positiveUnitaryChart {n : ℕ} (hn : 0 < n) (y : targetBox n) : UnitaryPair n :=
  (⟨(positiveTargetChart y.val).1, (positiveTargetChart_unitary hn y.prop).1⟩,
    ⟨(positiveTargetChart y.val).2, (positiveTargetChart_unitary hn y.prop).2⟩)

/-- The unitary-valued target section is continuous. -/
theorem continuous_positiveUnitaryChart {n : ℕ} (hn : 0 < n) :
    Continuous (positiveUnitaryChart hn) := by
  have h : Continuous (fun y : targetBox n => positiveTargetChart y.val) :=
    (positiveTargetChart_analyticOn hn).continuousOn.domRestrict
  exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)

/-- Lebesgue coordinate measure on the target box. -/
def unitaryChartMeasure (n : ℕ) : Measure (targetBox n) :=
  volume.comap Subtype.val

/-- The coordinate measure has the exact mass of the target box. -/
theorem unitaryChartMeasure_univ (n : ℕ) :
    unitaryChartMeasure n univ = volume (targetBox n) := by
  rw [unitaryChartMeasure, comap_subtype_coe_apply (isOpen_targetBox n).measurableSet]
  simp only [image_univ, Subtype.range_coe]

/-- The target box has finite Lebesgue volume. -/
theorem volume_targetBox_lt_top (n : ℕ) : volume (targetBox n) < ⊤ := by
  apply lt_of_le_of_lt (measure_mono (t := Icc (fun _ => -beta n) (fun _ => beta n)) ?_)
    isCompact_Icc.measure_lt_top
  intro y hy
  exact ⟨fun i => (mem_targetBox.mp hy i).1.le, fun i => (mem_targetBox.mp hy i).2.le⟩

/-- The target coordinate measure is finite. -/
instance unitaryChartMeasure_finite (n : ℕ) : IsFiniteMeasure (unitaryChartMeasure n) where
  measure_univ_lt_top := (unitaryChartMeasure_univ n).trans_lt (volume_targetBox_lt_top n)

/-- The target coordinate measure is nonzero. -/
theorem unitaryChartMeasure_ne_zero (n : ℕ) : unitaryChartMeasure n ≠ 0 := by
  intro hzero
  have hpos := (isOpen_targetBox n).measure_ne_zero volume ⟨0, zero_mem_targetBox n⟩
  apply hpos
  rw [← unitaryChartMeasure_univ, hzero]
  simp only [Measure.coe_zero, Pi.zero_apply]

/-- Measurable unitary target sets missed by every translated coordinate section
are null for any left-invariant s-finite target measure. -/
theorem measure_zero_of_positiveUnitaryChart_ae {n : ℕ} (hn : 0 < n)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ]
    {s : Set (UnitaryPair n)} (hs : MeasurableSet s)
    (hnull : ∀ G : UnitaryPair n,
      ∀ᵐ y ∂unitaryChartMeasure n, positiveUnitaryChart hn y * G ∉ s) : μ s = 0 :=
  measure_zero_of_translated_chart_ae μ (unitaryChartMeasure n) (unitaryChartMeasure_ne_zero n)
    (continuous_positiveUnitaryChart hn).measurable hs hnull

end CompactIncidence
