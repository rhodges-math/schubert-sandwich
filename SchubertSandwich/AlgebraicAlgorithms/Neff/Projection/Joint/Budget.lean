import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.ShapeBounds
import SchubertSandwich.AlgebraicAlgorithms.Algebra.TaylorNumeratorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.InterpolationAddressBudget

/-! # A common word length for coordinate interpolation, pairing and rounding -/

namespace RelativizedClasses

open PolynomialSystems

/-- The projection of a layer of degree at most `degree` has degree at most `degree * degree`. -/
def neffProjectionDegreeCap (degree : ℕ) : ℕ := degree * degree

/-- Heights from the original split are retained when widening to the common arithmetic word. -/
def neffJointCoordinateBits (constant power degree bits precision : ℕ) : ℕ :=
  2 ^ neffJointProjectionSplitBound constant power degree (neffProjectionDegreeCap degree)
    bits precision

/-- A common denominator for two coordinate fractions adds their heights and one sum bit. -/
def neffJointPairBits (constant power degree bits precision : ℕ) : ℕ :=
  let b := neffJointCoordinateBits constant power degree bits precision
  b + b + 1

/-- Final signed division uses two additional dyadic digits. -/
def neffJointRoundingWidth (constant power degree bits precision : ℕ) : ℕ :=
  neffJointPairBits constant power degree bits precision + (precision + 2)

/-- The largest degree fixes the number of interpolation samples. -/
def neffJointInterpolationCount (degree : ℕ) : ℕ := (degree + degree) * degree + 1

/-- All samples in the interpolation grid fit this coefficient width. -/
def neffJointInterpolationSampleBits (degree bits : ℕ) : ℕ :=
  let count := neffJointInterpolationCount degree
  neffCoordinateWidth degree bits + count + count ^ 2

/-- The residual test squares the cleared value and scales by the squared radius. -/
def neffJointResidualWidth (degree bits pairBits threshold : ℕ) : ℕ :=
  2 * (3 * degree + bits + pairBits * degree) + 2 * threshold

/-- An explicit capacity for the parts not covered by the interpolation address bound. -/
def neffJointArithmeticCapacity (constant power degree bits precision : ℕ) : ℕ :=
  let c := neffJointCoordinateBits constant power degree bits precision
  let b := neffJointPairBits constant power degree bits precision
  let w := neffJointRoundingWidth constant power degree bits precision
  let p := neffProjectionDegreeCap degree
  let threshold := neffJointProjectionThresholdBits degree bits (.atCap p)
  4 + c + (degree + degree + 2) + (p + 1) + (bits + precision + 5) +
    (neffJointResidualWidth degree bits b threshold + 2) + fixedScaleDivisionCapacity (w + 1) w

/-- One unary address exponent serves every padded degree arm. -/
def neffJointArithmeticExponent (constant power degree bits precision : ℕ) : ℕ :=
  max (interpolationAddressBudget (neffJointInterpolationCount degree).size
    (neffJointInterpolationSampleBits degree bits))
    (neffJointArithmeticCapacity constant power degree bits precision).size

/-- The exact resource inequalities needed by the arithmetic circuits of an arm. -/
structure NeffJointArithmeticBounds
    (constant power degreeCap bits precision layer q : ℕ) (d : NeffJointProjectionDegrees)
      : Prop where
  exponent : 2 ≤ q
  layerFits : layer < taylorBankHalf q
  sylvesterRows : layer + layer + 1 ≤ 2 ^ q
  projectionDegreeFits : neffProjectionDegreeCap degreeCap < 2 ^ q
  interpolationCount : neffJointInterpolationCount layer + 1 ≤ 2 ^ q
  interpolationDivision :
    let W := integerGridDeterminantWidth (neffJointInterpolationCount layer)
      (neffJointInterpolationSampleBits layer bits)
    fixedScaleDivisionCapacity (W + 1) W < 2 ^ q
  splitFits : neffJointProjectionSplitBound constant power degreeCap
    (neffProjectionDegreeCap degreeCap) bits precision ≤ q
  residual : neffJointResidualWidth layer bits (neffJointPairBits constant power degreeCap
    bits precision)
    (neffJointProjectionThresholdBits layer bits d) < 2 ^ q - 1
  roundingDivision :
    let w := neffJointRoundingWidth constant power degreeCap bits precision
    fixedScaleDivisionCapacity (w + 1) w < 2 ^ q
  numeratorBits : bits + precision + 5 ≤ 2 ^ q

private theorem projectionCount_mono {layer degreeCap : ℕ} (hl : layer ≤ degreeCap) :
    neffJointInterpolationCount layer ≤ neffJointInterpolationCount degreeCap := by
  unfold neffJointInterpolationCount
  gcongr

private theorem projectionSampleBits_mono {layer degreeCap bits : ℕ} (hl : layer ≤ degreeCap) :
    neffJointInterpolationSampleBits layer bits ≤ neffJointInterpolationSampleBits degreeCap
      bits := by
  unfold neffJointInterpolationSampleBits
  dsimp only
  apply Nat.add_le_add (Nat.add_le_add ?_ (projectionCount_mono hl))
    (Nat.pow_le_pow_left (projectionCount_mono hl) 2)
  unfold neffCoordinateWidth
  gcongr

/-- Increasing the common exponent preserves all arithmetic side conditions. -/
theorem neffJointArithmeticBounds_of_ge {constant power degreeCap bits precision layer q : ℕ}
    (hQ : neffJointArithmeticExponent constant power degreeCap bits precision ≤ q)
    (hl : layer ≤ degreeCap) (d : NeffJointProjectionDegrees)
    (hd : d.Bounded (neffProjectionDegreeCap degreeCap)) :
    NeffJointArithmeticBounds constant power degreeCap bits precision layer q d := by
  let count := neffJointInterpolationCount degreeCap
  let sampleBits := neffJointInterpolationSampleBits degreeCap bits
  let A := neffJointArithmeticCapacity constant power degreeCap bits precision
  obtain ⟨hGrid, hCap⟩ : interpolationAddressBudget count.size sampleBits ≤ q ∧ A.size ≤ q :=
    max_le_iff.mp hQ
  have hA : A < 2 ^ q := Nat.size_le.mp hCap
  unfold A neffJointArithmeticCapacity at hA
  dsimp only at hA
  have hPow : 4 < 2 ^ q := by omega
  have hq : 2 ≤ q := by
    have h : 2 < q := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hPow
    omega
  have hTaylor : layer + layer + 2 ≤ 2 ^ q := by omega
  have hc : neffJointInterpolationCount layer ≤ 2 ^ count.size :=
    (projectionCount_mono hl).trans (Nat.size_le.mp le_rfl).le
  have hs : neffJointInterpolationSampleBits layer bits ≤ 2 ^ count.size * (sampleBits + 1) :=
    (projectionSampleBits_mono hl).trans ((Nat.le_succ sampleBits).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  obtain ⟨hn, hw⟩ := integerGrid_capacity hc hs
  have hGridPow := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hGrid
  obtain ⟨_, _, _, hThreshold⟩ := neffJointProjectionParameters_le hl bits precision d hd
  have hResidual : neffJointResidualWidth layer bits
      (neffJointPairBits constant power degreeCap bits precision)
      (neffJointProjectionThresholdBits layer bits d) ≤
      neffJointResidualWidth degreeCap bits (neffJointPairBits constant power degreeCap
        bits precision)
        (neffJointProjectionThresholdBits degreeCap bits (.atCap (neffProjectionDegreeCap
          degreeCap))) := by
    unfold neffJointResidualWidth
    gcongr
  have hHalf := taylorBankHalf_double (show 0 < q by omega)
  refine ⟨hq, by omega, by omega, by omega, hn.trans hGridPow, hw.trans_le hGridPow,
    ?_, by omega, by omega, by omega⟩
  · have hs : neffJointCoordinateBits constant power degreeCap bits precision < 2 ^ q := by
      omega
    exact ((pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hs).le

end RelativizedClasses
