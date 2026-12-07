import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityProj
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Grid
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedDegree

/-! # The common precision also fits the original Sylvester Gram tests -/

namespace PolynomialSystems

open RelativizedClasses

/-- Both sides of a padded Sylvester test contribute their chosen order. -/
abbrev samplingOriginalGramOrder (n d : ℕ) : ℕ :=
  sampleFactorBound n d + sampleTestDegreeBound n d

/-- The product of the two input entries adds their bit widths and the
summation adds the size of the Sylvester matrix. -/
abbrev samplingOriginalGramEntryBits (t L W : ℕ) : ℕ :=
  (2 * samplingDimensionExponent t L + 1) + 2 * samplingChartCoefficientBits t L W + 1

/-- All choices of padded orders use the same exact interpolation width. -/
abbrev samplingOriginalGramSampleBits (n b d t L W base : ℕ) : ℕ :=
  sturmTaggedSampleBits (samplingOriginalGramOrder n d) (samplingOriginalGramEntryBits t L W)
    (base ^ (b + 1))

/-- Degree, grid and exact signed division room for every original Gram address. -/
structure SamplingOriginalGramCapacity (n b d t L B W base q : ℕ) : Prop where
  radix : 1 < base
  word : 0 < q
  orderExponent : WithinExponent (2 * samplingDimensionExponent t L + 1) (samplingOriginalGramOrder
    n d)
  orderRadix : samplingOriginalGramOrder n d < base
  orderWord : samplingOriginalGramOrder n d + 1 ≤ 2 ^ q
  rowCount : samplingOriginalGramOrder n d < 2 ^ samplingTarskiAddressExponent n d
  square : samplingOriginalGramOrder n d * samplingOriginalGramOrder n d ≤ 2 ^ q
  degree : (samplingOriginalGramOrder n d + 1) * max 1 (2 * samplingTestBaseDegree n d B) < base
  grid : base ^ (b + 1) + 1 ≤ 2 ^ q
  division :
    let width := integerGridDeterminantWidth (base ^ (b + 1))
      (samplingOriginalGramSampleBits n b d t L W base)
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q

private theorem samplingOriginalGramOrder_lt_rows (n d : ℕ) :
    samplingOriginalGramOrder n d < 2 ^ samplingTarskiAddressExponent n d := by
  have hS : 1 ≤ sparseSturmSupport (sampleFactorBound n d) := by
    unfold sparseSturmSupport
    exact (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  have hD : sampleTestDegreeBound n d ≤ sparseSturmSupport (sampleFactorBound n d) *
      (2 * sampleTestDegreeBound n d) := by
    simpa only [one_mul] using Nat.mul_le_mul hS (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  exact (Nat.add_le_add_left hD _).trans_lt (samplingTarskiDegreeBound_lt n d)

/-- The shape's radix, address budget and word exponent imply the arithmetic and interpolation
bounds for the original Gram projection. -/
theorem samplingOriginalGramCapacity_of_shape {m n b d t L B W V base q a : ℕ}
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d) (hB : WithinExponent L B)
    (hW : WithinExponent V (W + 1))
    (hBase : 2 ^ (128 * (samplingDimensionExponent t L + 2)) ≤ base)
    (hAddress : V + 512 * (samplingDimensionExponent t L + 1) ≤ a)
    (hGrid : WithinExponent a (base ^ (b + 1))) (hq : 6 * a + 9 ≤ q) :
    SamplingOriginalGramCapacity n b d t L B W base q := by
  let H := samplingDimensionExponent t L
  let C := samplingOriginalGramOrder n d
  let I := 2 * H + 1
  let U := samplingChartCoefficientBits t L W
  let E := samplingOriginalGramEntryBits t L W
  let D := samplingTestBaseDegree n d B
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hL : L ≤ H := by omega
  have hRadix : 1 < base :=
    (Nat.one_lt_pow (by omega : 128 * (H + 2) ≠ 0) (by decide : 1 < (2 : ℕ))).trans_le hBase
  change V + 512 * (H + 1) ≤ a at hAddress
  have hTwo : WithinExponent 1 2 := le_rfl
  have hF : WithinExponent H (sampleFactorBound n d) := (projectionDimension_exponent hn hd).1
  have hT : WithinExponent (2 * H) (sampleTestDegreeBound n d) :=
    (hF.mul (max_le (WithinExponent.one H) (hd.mono hL))).mono (by omega)
  have hC : WithinExponent I C := (hF.add hT).mono (by omega)
  have hProj : WithinExponent (24 * H) (samplingProjectionBaseDegree n d B) :=
    (samplingProjection_resourceBounds hn hm hd hB).2
  have hDegree : WithinExponent (24 * H + 1) ((C + 1) * max 1 (2 * D)) := by
    have hCap : (C + 1) * max 1 (2 * D) ≤ samplingProjectionBaseDegree n d B + (C + 1) := by
      calc
        _ ≤ (C + 1) * (2 * D + 1) :=
          Nat.mul_le_mul_left _ (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))
        _ = _ := by rw [Nat.mul_add, Nat.mul_one]
    exact ((hProj.add hC.succ).narrow hCap).mono (by omega)
  have hU : WithinExponent (V + 64 * H) U :=
    hW.mul (show WithinExponent (64 * H) (2 ^ (64 * H)) from le_rfl)
  have hE : WithinExponent (V + 64 * H + 3) E :=
    (((WithinExponent.self I).add (hTwo.mul hU)).succ).mono (by omega)
  have hCa : WithinExponent a C := hC.mono (by omega)
  have hEt : 64 * H + 3 ≤ 512 * (H + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
  have hEa : WithinExponent a E := hE.mono
    ((Nat.add_assoc V (64 * H) 3).le.trans ((Nat.add_le_add_left hEt V).trans hAddress))
  have hDivision := sturmTaggedDivisionCapacity_lt hCa hEa hGrid
  refine ⟨hRadix, by omega, hC, ?_, (sturmArithmeticAddress_lt hCa hq).le,
    samplingOriginalGramOrder_lt_rows n d, (hC.mul hC).mono (by omega), ?_,
    (sturmArithmeticAddress_lt hGrid hq).le, hDivision.trans_le (Nat.pow_le_pow_right
      (by decide) hq)⟩
  · exact hC.trans_lt ((Nat.pow_lt_pow_right (by decide) (by omega)).trans_le hBase)
  · exact hDegree.trans_lt ((Nat.pow_lt_pow_right (by decide) (by omega)).trans_le hBase)

end PolynomialSystems
