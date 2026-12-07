import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.PolynomialPower

/-! # Register dimensions of Gaussian multiplication and powering -/

namespace RelativizedClasses

/-- Four products run in parallel, then one adder layer sequence and the output routes. -/
theorem gaussianConvolution_depth (q : ℕ) :
    (gaussianConvolution q).depth = 18 + 2 * q + 2 * (q * (2 * q + 9)) := by
  change ((0 + (1 + (convolutionSeparated q).depth)) + (1 + (carryAdderSchedule q).depth) +
    (1 + 0)) + (1 + 0) = _
  rw [convolutionSeparated_depth, carryAdder_depth]
  omega

/-- A padded exponentiation tree uses one Gaussian convolution per level on each path. -/
theorem gaussianPolynomialPower_depth (q count power : ℕ) :
    (gaussianPolynomialPower q count power).depth =
      1 + count * (19 + 2 * q + 2 * (q * (2 * q + 9))) := by
  have h := (encodedPowerSchedule_dimensions (count := count) (power := power)
    (gaussianConvolution q) rfl (fun bit => decide (bit = 0))).2
  have hd : (gaussianConvolution q).depth + 1 = 19 + 2 * q + 2 * (q * (2 * q + 9)) := by
    rw [gaussianConvolution_depth]
    omega
  rw [hd] at h
  exact h

end RelativizedClasses
