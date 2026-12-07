import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.DerivativePolynomial

/-! # Geometric interpretation of the squared derivative bounds -/

namespace Sandwich
open MvPolynomial

/-- On full charts the squared test is the square-root dimension bound on the derivative row. -/
theorem squaredSlabTolerance_full (b d L : ℕ) (r : ℝ) :
    r ^ 2 ≤ squaredSlabTolerance true b d L ↔
      |r| ≤ Real.sqrt (d : ℝ) * encodedTargetRadius b d L := by
  have h : 0 ≤ Real.sqrt (d : ℝ) * encodedTargetRadius b d L := by
    unfold encodedTargetRadius targetRadix
    positivity
  change r ^ 2 ≤ (d : ℝ) * encodedTargetRadius b d L ^ 2 ↔ _
  have hs : (Real.sqrt (d : ℝ) * encodedTargetRadius b d L) ^ 2 =
      (d : ℝ) * encodedTargetRadius b d L ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [← hs, sq_le_sq, abs_of_nonneg h]

/-- On radial faces the squared test imposes an exact left kernel on the free derivatives. -/
theorem squaredSlabTolerance_face (b d L : ℕ) (r : ℝ) :
    r ^ 2 ≤ squaredSlabTolerance false b d L ↔ r = 0 := by
  change r ^ 2 ≤ 0 ↔ r = 0
  constructor
  · intro h
    exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg r))
  · rintro rfl
    norm_num

end Sandwich
