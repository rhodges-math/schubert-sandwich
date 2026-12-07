import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.Capture
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityDirectory

/-! # Execute a single sampling chart with the common radix and word width -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The objective is always active, and a feasibility row is active at its first occurrence. -/
noncomputable def augmentedChartSlotActive (m n d chart i : ℕ) : Bool :=
  decide (i = 0 ∨ i - 1 < n + 1 ∧
    samplingProjectionRowFresh m n d (augmentedChartSampleAddress m n d chart) (i - 1))

/-- At the ordinal of a chart, the activity test uses exactly that chart's stationary row
selection. -/
theorem augmentedChartSlotActive_at {m n d : ℕ} (s : SamplingShape m n d) :
    augmentedChartSlotActive m n d ((samplingShapeOrdinal m n d).index s).val =
      stationaritySlotActive s.rows := by
  classical
  funext i
  let t : SamplingProjectionAddress m n d := .parameterCoeff ⟨0, Nat.succ_pos _⟩
  rw [augmentedChartSlotActive, augmentedChartSampleAddress_at]
  by_cases h0 : i = 0
  · simp only [stationaritySlotActive, h0, ite_true, true_or, decide_true]
  · rw [stationaritySlotActive, ite_eq_right h0]
    by_cases hi : i - 1 < n + 1
    · rw [dite_eq_left hi]
      have hf := samplingProjectionRowFresh_index s t ⟨i - 1, hi⟩
      change samplingProjectionRowFresh m n d ((samplingProjectionOrdinal m n d).index (s, t)).val
        (i - 1) ↔ _ at hf
      simp only [h0, false_or, hi, true_and]
      exact decide_eq_decide.mpr hf
    · rw [dite_eq_right hi]
      simp only [h0, false_or, hi, false_and, decide_false]

private theorem augmentedChartSlotInactive_fp {m n d chart i : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) (hc : DirectoryNat chart)
    (hi : DirectoryNat i) :
    FPPred (fun x => augmentedChartSlotActive (m x) (n x) (d x) (chart x) (i x) = false) := by
  let a := hc.mul (DirectoryNat.samplingProjectionAddressOrdinal_size hm hn hd)
  let ix := hi.sub (.constant 1)
  let row := DirectoryNat.samplingProjectionRowFresh_fpPred hm hn hd a ix
  exact ((hi.eq (.constant 0)).or ((ix.lt ((DirectoryNat.ofUnary hn).add (.constant 1))).and
    row)).not.of_iff
    (fun x => by
      unfold augmentedChartSlotActive augmentedChartSampleAddress
      exact ⟨decide_eq_false, of_decide_eq_false⟩)

/-- The outer pencil produces the chart packet retained by the root-test circuits. -/
noncomputable def augmentedChartRunPacketSchedule (S : LayerSchedule)
    (q n b m d base scale size weight chart : ℕ) : LayerSchedule :=
  let f := readSamplingShapeFields n d chart
  let P := projectedChartPrefix q
  let rb := samplingStationarityRowBits n scale size weight
  let count := base ^ (n + 1 + b + 1)
  let sw := integerGridDeterminantWidth count (samplingStationaritySampleBits n b d rb base)
  let O := augmentedChartCapture S q m n d base chart
  let side := augmentedChartCaptureSide S q m n d base chart
  let A := stationarityScheduleRetaining O q (n + 1) (n + 1) 1 base count sw side (m * P)
    (augmentedChartSlotActive m n d chart)
  let bits := samplingOuterSampleBits n b d rb base
  let width := samplingChartHasseWidth n d base (samplingChartCoefficientBits scale size weight)
  augmentedChartPacket A q n b m d base bits f.outerOrder f.innerOrder f.liftOrder f.direction
    f.chartOrder width P

/-- The outer pencil produces the chart and both banks of root tests. -/
noncomputable def augmentedChartRun (S : LayerSchedule)
    (q n b m d base scale size weight chart : ℕ) : LayerSchedule :=
  chartMomentBank (augmentedChartRunPacketSchedule S q n b m d base scale size weight chart)
    q q b m n d base

/-- The chart packet schedule takes exactly the original source literals. -/
theorem augmentedChartPacket_literalCount (S : LayerSchedule)
    (q n b m d base scale size weight chart : ℕ) :
    (augmentedChartRunPacketSchedule S q n b m d base scale size weight chart).literalCount =
      S.literalCount := rfl

/-- The chart moment bank consumes exactly the source schedule's literals. -/
theorem chartMomentBank_literalCount (S : LayerSchedule) (q t b m n d base : ℕ) :
    (chartMomentBank S q t b m n d base).literalCount = S.literalCount := rfl

/-- The complete augmented chart run consumes exactly the source literals. -/
theorem augmentedChartRun_literalCount (S : LayerSchedule)
    (q n b m d base scale size weight chart : ℕ) :
    (augmentedChartRun S q n b m d base scale size weight chart).literalCount = S.literalCount := by
  exact (chartMomentBank_literalCount _ _ _ _ _ _ _ _).trans
    (augmentedChartPacket_literalCount S q n b m d base scale size weight chart)

/-- A chart run including its sampling packet and moment bank has a polynomial-time directory. -/
theorem augmentedChartRun_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q n b m d base scale size weight chart momentBits : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hm : DirectoryNat m) (hd : DirectoryNat d)
    (hBase : DirectoryNat base) (ht : UnaryFn scale) (hL : UnaryFn size) (hW : DirectoryNat weight)
    (hc : DirectoryNat chart) (ha : UnaryFn momentBits) (hMoment : ∀ x, 6 * m x + 3 ≤ 2 ^
      momentBits x) :
    LayerDirectory (fun x => augmentedChartRun (S x) (q x) (n x) (b x) (m x) (d x) (base x)
      (scale x) (size x) (weight x) (chart x)) := by
  let N := DirectoryNat.twoPow hq
  let P := N.mul N
  let extra := hm.mul P
  let addr := hc.mul (DirectoryNat.samplingProjectionAddressOrdinal_size hm hn hd)
  let slots := hn.add (.const 1)
  let count := hBase.powUnary ((slots.add hb).add (.const 1))
  let tail := samplingObjectiveBank_directory
    (samplingDeformationBank_directory (LayerDirectory.source hS.width) hq hm hn hd hBase
      addr ha hMoment)
    hq hn hd hBase
  let capture := augmentedChartCapture_directory hS hq hm hn hd hBase hc ha hMoment
  have inactive : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat i → FPPred (fun x =>
        augmentedChartSlotActive (m (shape x)) (n (shape x)) (d (shape x)) (chart (shape x))
          (i x) = false) :=
    fun hf hi => augmentedChartSlotInactive_fp (hm.comp hf) (hn.comp hf) (hd.comp hf)
      (hc.comp hf) hi
  let stationarity := stationarityScheduleRetaining_directory
    (active := fun x i => augmentedChartSlotActive (m x) (n x) (d x) (chart x) i)
    capture hq (.ofUnary slots) slots
    (.const 1) hBase count (DirectoryNat.samplingStationarityWidth_field hn hb hd ht hL hW hBase)
    tail.width extra inactive
  let f := readSamplingShapeFields_directory hn hd hc
  let degree := ((DirectoryNat.constant 2).mul hd).mul ((DirectoryNat.constant 1).add
    (.ofUnary slots))
  let C := outerPencilChartWithParameterDirectory stationarity hq hn hb hBase degree
    (DirectoryNat.samplingOuterSampleBits_field hn hb hd ht hL hW hBase)
    f.outerOrder f.innerOrder f.liftOrder f.direction f.chartOrder
    (DirectoryNat.samplingChartHasseWidth_field hn hd ht hL hW hBase) P extra
  exact chartMomentBank_directory C hq hq hb hm hn hd hBase

end RelativizedClasses
