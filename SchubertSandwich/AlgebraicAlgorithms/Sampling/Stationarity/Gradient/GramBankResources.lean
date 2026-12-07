import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramBank
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Resources of the physical Gram bank -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent

private theorem gramAdder_depth (q : ℕ) : (densePolynomialLinearOp q false).depth = 2 * q + 10 := by
  change (0 + (1 + (carryAdderSchedule q).depth)) + (1 + 0) = _
  rw [carryAdder_depth]
  omega

private theorem gramAdder_width (q : ℕ) :
    WithinExponent (3 * q + 4) (densePolynomialLinearOp q false).width := by
  let W := 2 ^ q
  have hW : WithinExponent q W := le_rfl
  have hP := hW.mul hW
  have hL := (show WithinExponent 1 2 from le_rfl).mul hP
  have hA := hW.mul (show WithinExponent (2 * q + 4) (carryAdderSchedule q).width
    from carryAdder_width_le q)
  change max (max (2 * (W * W)) (W * (carryAdderSchedule q).width)) (W * W) ≤ _
  exact max_le (max_le (hL.mono (by omega)) (hA.mono (by omega))) (hP.mono (by omega))

/-- The Gram product schedule has depth determined by the word exponent. -/
theorem gramPolynomialProduct_depth (q rows cols : ℕ) :
    (polynomialMatrixProductSchedule q rows cols rows).depth =
      q * (7 + 2 * (q * (2 * q + 9))) + q * (2 * q + 11) + 2 := by
  have hP : (densePolynomialProductBank q q).depth = q * (7 + 2 * (q * (2 * q + 9))) := by
    change 0 + q * ((convolutionSeparated q).depth + 1) = _
    rw [Nat.zero_add, convolutionSeparated_depth,
      show (6 + 2 * (q * (2 * q + 9))) + 1 = 7 + 2 * (q * (2 * q + 9)) by omega]
  have hS : (densePolynomialSumBank q q).depth = q * (2 * q + 11) := by
    change 0 + q * ((densePolynomialLinearOp q false).depth + 1) = _
    rw [Nat.zero_add, gramAdder_depth,
      show 2 * q + 10 + 1 = 2 * q + 11 by omega]
  change (0 + (1 + (densePolynomialProductBank q q).depth)) +
    (1 + (densePolynomialSumBank q q).depth) = _
  rw [hP, hS]
  omega

/-- The Gram polynomial product fits an exponential register bound in the word exponent. -/
theorem gramPolynomialProduct_width (q rows cols : ℕ) :
    WithinExponent (9 * q + 4) (polynomialMatrixProductSchedule q rows cols rows).width := by
  let W := 2 ^ q
  have hW : WithinExponent q W := le_rfl
  have hP := hW.mul hW
  have hSource := (show WithinExponent 1 2 from le_rfl).mul (hP.mul hP)
  have hProduct : WithinExponent (q + q + (q + (6 * q + 4)))
      ((W * W) * (densePolynomialProductBank q q).width) :=
    hP.mul (hW.mul (convolutionSeparated_width_le q))
  have hSum : WithinExponent (q + (q + (3 * q + 4))) (W * (densePolynomialSumBank q q).width) :=
    hW.mul (hW.mul (gramAdder_width q))
  change max (max (2 * ((W * W) * (W * W))) ((W * W) * (densePolynomialProductBank q q).width))
    (W * (densePolynomialSumBank q q).width) ≤ _
  exact max_le (max_le (hSource.mono (by omega)) (hProduct.mono (by omega)))
    (hSum.mono (by omega))

end RelativizedClasses
