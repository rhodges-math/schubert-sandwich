import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityPacket
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Bank.Resources

/-! # Prepare the stationary rows and retain the split atoms in one frame -/

namespace PolynomialSystems

open MvPolynomial RelativizedClasses

/-- Renaming variables along an equality of dimensions leaves the radix polynomial unchanged. -/
theorem radixPolynomial_rename_cast {a b : ℕ} (h : a = b) (base : ℕ)
    (p : MvPolynomial (Fin a) ℤ) : radixPolynomial base (rename (Fin.cast h) p) = radixPolynomial
      base p := by
  subst b
  change radixPolynomial base (rename id p) = _
  rw [rename_id_apply]

/-- The physical objective and deformation rows use exactly the symbolic rows' radix
coefficients. -/
theorem samplingStationarityRows_radix {n b m d w : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ) (s : SamplingShape m n d)
    (base : ℕ) (i : Fin (n + 2)) :
    radixPolynomial base (samplingStationarityRows (fun j => splitBlockPolynomial e (g j)) s i) =
      radixPolynomial base (Fin.cases (samplingObjectivePolynomial (Nat.le_add_right n b) d)
        (samplingDeformationPolynomial (Nat.le_add_right n b) (samplingFiberPolynomial e g)
          s) i) := by
  refine Fin.cases ?_ (fun row => ?_) i
  · rw [Fin.cases_zero, samplingStationarityRows, flatSamplingObjectiveRow,
    radixPolynomial_rename_cast]
    rfl
  · rw [Fin.cases_succ, samplingStationarityRows, flatSamplingFeasibilityRow,
    radixPolynomial_rename_cast]

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- The projection ordinal's first address within each chart has the parameter tag. -/
def augmentedChartSampleAddress (m n d chart : ℕ) : ℕ :=
  chart * (samplingProjectionAddressOrdinal m n d).size

/-- The sample address of a chart is the projection ordinal of that chart's constant parameter
coefficient. -/
theorem augmentedChartSampleAddress_at {m n d : ℕ} (s : SamplingShape m n d) :
    augmentedChartSampleAddress m n d ((samplingShapeOrdinal m n d).index s).val =
      ((samplingProjectionOrdinal m n d).index
        (s, .parameterCoeff ⟨0, Nat.succ_pos _⟩)).val := by
  rw [samplingProjectionOrdinal, FiniteOrdinal.prod_index_val]
  rfl

/-- Run the stationary objective capture at the chart's sample address while keeping the packed
original atoms. -/
noncomputable abbrev augmentedChartCapture (S : LayerSchedule) (q m n d base chart : ℕ)
    : LayerSchedule :=
  samplingObjectiveCapture S q m n d base (augmentedChartSampleAddress m n d chart)
    (m * projectedChartPrefix q) AddressedGate.copy

/-- Locate the carried source slice after the chart objective workspace. -/
noncomputable abbrev augmentedChartCaptureSide (S : LayerSchedule) (q m n d base chart : ℕ) : ℕ :=
  (samplingObjectiveTail S.width q m n d base (augmentedChartSampleAddress m n d chart)).width

/-- The chart objective capture has a polynomial-time directory with a sufficiently large moment
address width. -/
theorem augmentedChartCapture_directory {S : List Bool → LayerSchedule} (hs : LayerDirectory S)
    {q m n d base chart momentBits : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hb : DirectoryNat base) (hc : DirectoryNat chart) (ha : UnaryFn momentBits)
    (hMoment : ∀ x, 6 * m x + 3 ≤ 2 ^ momentBits x) :
    LayerDirectory (fun x => augmentedChartCapture (S x) (q x) (m x) (n x) (d x) (base x)
      (chart x)) := by
  let N := DirectoryNat.twoPow hq
  let addr := hc.mul (DirectoryNat.samplingProjectionAddressOrdinal_size hm hn hd)
  exact samplingObjectiveCapture_directory hs hq hm hn hd hb addr ha hMoment (hm.mul (N.mul N))
    (fun _ _ hi => DirectoryGate.copy hi)

/-- One preparation preserves the original atom bits and constructs the exact matrix rows. -/
theorem augmentedChartCapture_reads {S : LayerSchedule} {q m n b d w base B : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ) (s : SamplingShape m n d)
    (hd : 1 < d) (hDegree : ∀ i, (g i).totalDegree ≤ d - 1)
    (capacity : SamplingChartDegreeBounds n d B base) (input : Fin S.literalCount → Bool)
    (hRead : SamplingLiftCoefficientReader q (S.contents input S.depth)
      (fun i => radixPolynomial base (samplingFiberPolynomial e g i))) :
    let chart := ((samplingShapeOrdinal m n d).index s).val
    let T := augmentedChartCapture S q m n d base chart
    let side := augmentedChartCaptureSide S q m n d base chart
    (∀ (row : Fin (n + 2)) (bit : Fin (stationarityGradientPrefix q)),
      T.contents input T.depth (row.val * stationarityGradientPrefix q + bit.val) =
        polynomialPrefixBits (radixWordPolynomial base
          (samplingStationarityRows (fun i => splitBlockPolynomial e (g i)) s row)) bit) ∧
      SamplingLiftCoefficientReader q (fun i => T.contents input T.depth (side + i))
        (fun i => radixPolynomial base (flattenFiber n b (splitBlockPolynomial e (g i)))) := by
  intro chart T side
  let t : SamplingProjectionAddress m n d := .parameterCoeff ⟨0, Nat.succ_pos _⟩
  have hAddress : augmentedChartSampleAddress m n d chart =
      ((samplingProjectionOrdinal m n d).index (s, t)).val := augmentedChartSampleAddress_at s
  have hAtomDegree (i : Fin m) : (samplingFiberPolynomial e g i).totalDegree ≤ d - 1 :=
    (totalDegree_rename_le _ _).trans (hDegree i)
  have hRadix : max (d - 1 + 1) d + 1 < base := by
    have h := capacity.row
    omega
  constructor
  · intro row bit
    have h := samplingObjectiveCapture_fullPrefix (extra := m * projectedChartPrefix q)
      capacity.radix (Nat.le_add_right n b) input (samplingFiberPolynomial e g) hRead hAtomDegree
      hRadix s t AddressedGate.copy row bit
    change (samplingObjectiveCapture S q m n d base _ _ _).contents input _ _ = _ at h
    rw [← hAddress] at h
    rw [radixWordPolynomial, samplingStationarityRows_radix]
    exact h
  · intro atom slot bit
    dsimp only
    rw [flattenFiber_splitBlockPolynomial]
    exact samplingObjectiveCapture_atomPrefix input _ hRead atom slot bit

end RelativizedClasses
