import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantCircuit
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.GridSize
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # Depth and width of the integer interpolation determinant -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent PolynomialSystems.Berkowitz

private theorem integerGridPowerFrame_width_le (q : ℕ) :
    WithinExponent (5 * q + 6) (integerGridPowerFrame q).width := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hSquare := hN.mul hN
  have hBank := hN.mul (powerBank_width_le q)
  change WithinExponent (5 * q + 6) (max (2 ^ q * 2 ^ q) (2 ^ q * (powerBank q).width + 2 ^
    q * 2 ^ q))
  exact max_le (hSquare.mono (by omega)) ((hBank.add hSquare).mono (by omega))

/-- Bound the interpolation width when the full coefficient prefix fits the common word exponent. -/
theorem integerGridFromSamples_width_le {q count width : ℕ} (hc : count + 1 ≤ 2 ^ q) :
    WithinExponent (10 * q + 6) (integerGridFromSamples q count width).width := by
  have hC : WithinExponent q (count + 1) := hc
  have hc' : WithinExponent q count := (Nat.le_succ _).trans hc
  have hD := hC.mul (berkowitzDeterminantSchedule_width_le q count)
  have hV := hc'.mul (parallelDivisionSchedule_width_le q width)
  change WithinExponent (10 * q + 6) (max (integerGridPowerFrame q).width
    (max ((count + 1) * (berkowitzDeterminantSchedule q count).width)
      (count * (parallelDivisionSchedule q width).width)))
  exact max_le ((integerGridPowerFrame_width_le q).mono (by omega))
    (max_le (hD.mono (by omega)) (hV.mono (by omega)))

/-- The radix determinant interpolation uses a fixed polynomial in the word length. -/
theorem polynomialDeterminantSchedule_width_le {q n count width : ℕ} (hc : count + 1 ≤ 2 ^ q) :
    (polynomialDeterminantSchedule q n count width).width ≤ 2 ^ (10 * q + 6) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hLeft := (hN.mul hN).mul (integerPolynomialGrid_width_le q)
  have hRight := hN.mul (berkowitzDeterminantSchedule_width_le q n)
  change WithinExponent (10 * q + 6) (max
    (max ((2 ^ q * 2 ^ q) * (integerPolynomialGrid q).width)
      (2 ^ q * (berkowitzDeterminantSchedule q n).width))
    (integerGridFromSamples q count width).width)
  exact max_le (max_le (hLeft.mono (by omega)) (hRight.mono (by omega)))
    (integerGridFromSamples_width_le hc)

private theorem gridDepth_le (q : ℕ) : (integerPolynomialGrid q).depth ≤ 32 * (q + 1) ^ 3 := by
  rw [integerPolynomialGrid_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem determinantDepth_le (q n : ℕ) :
    (berkowitzDeterminantSchedule q n).depth ≤ 64 * (q + 1) ^ 3 := by
  apply (berkowitzDeterminantSchedule_depth_le q n).trans
  rw [wordSubtractSchedule_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem divisionDepth_le (q width : ℕ) :
    (parallelDivisionSchedule q width).depth ≤ 60 * (q + 1) ^ 3 := by
  rw [parallelDivisionSchedule_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

private theorem powerFrameDepth_le (q : ℕ) : (integerGridPowerFrame q).depth ≤ 16 *
    (q + 1) ^ 3 := by
  change 0 + (1 + (powerBank q).depth) ≤ _
  rw [powerBank_depth]
  nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]

/-- All interpolation stages have cubic depth in the binary word address length. -/
theorem polynomialDeterminantSchedule_depth_le (q n count width : ℕ) :
    (polynomialDeterminantSchedule q n count width).depth ≤ 256 * (q + 1) ^ 3 := by
  change (integerPolynomialGrid q).depth + (1 + (berkowitzDeterminantSchedule q n).depth) +
    (1 + ((integerGridPowerFrame q).depth +
      (1 + ((berkowitzDeterminantSchedule q count).depth + (1 + (parallelDivisionSchedule q
        width).depth))))) ≤ _
  have h := gridDepth_le q
  have h₁ := determinantDepth_le q n
  have h₂ := determinantDepth_le q count
  have h₃ := divisionDepth_le q width
  have h₄ := powerFrameDepth_le q
  have hp : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  omega

end RelativizedClasses
