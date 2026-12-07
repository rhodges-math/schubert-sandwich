import SchubertSandwich.RationalRotations.Block

/-! # The two-coordinate rotation matrix -/

namespace CompactIncidence

open RationalRotations

/-- Each rotation is its prescribed two-dimensional matrix divided by one plus the squared norm. -/
theorem rotationDisplay_spec (z : ℂ) :
    rotationBlock z = (1 + ((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹ •
      !![1 - ((‖z‖ ^ 2 : ℝ) : ℂ), -2 * star z; 2 * z, 1 - ((‖z‖ ^ 2 : ℝ) : ℂ)] := by
  rw [rotationBlock_eq_smul, Complex.normSq_eq_norm_sq]

end CompactIncidence
