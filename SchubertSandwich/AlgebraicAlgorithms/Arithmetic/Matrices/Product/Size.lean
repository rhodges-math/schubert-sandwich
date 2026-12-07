import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Routing

/-! # Depth and register count of the fixed-width matrix product -/

namespace RelativizedClasses

/-- Every product and every sum of a matrix product is performed in parallel. -/
theorem matrixProductSchedule_depth (q : ℕ) :
    (matrixProductSchedule q).depth = 3 + 2 * (q * (2 * q + 9)) := by
  change (0 + (1 + (productSchedule q).depth)) + (1 + (wordSumSchedule q).depth) = _
  rw [productSchedule_depth, wordSumSchedule_depth]
  omega

/-- A matrix product has a polynomial number of registers in the word width. -/
theorem matrixProductSchedule_width_le (q : ℕ) :
    (matrixProductSchedule q).width ≤ 2 ^ (6 * q + 4) := by
  let w := 2 ^ q
  have hSource : w * w * (2 * w) ≤ 2 ^ (6 * q + 4) := by
    change (2 ^ q * 2 ^ q) * (2 ^ 1 * 2 ^ q) ≤ _
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hProd : w * w * w * (productSchedule q).width ≤ 2 ^ (6 * q + 4) := by
    apply (Nat.mul_le_mul_left (w * w * w) (productSchedule_width_le q)).trans
    dsimp only [w]
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hSum : w * w * (wordSumSchedule q).width ≤ 2 ^ (6 * q + 4) := by
    change w * w * (w * (carryAdderSchedule q).width) ≤ _
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_left (w * w * w) (carryAdder_width_le q)).trans
    dsimp only [w]
    simp only [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change max (max (w * w * (2 * w)) (w * w * w * (productSchedule q).width))
    (w * w * (wordSumSchedule q).width) ≤ _
  exact max_le (max_le hSource hProd) hSum

end RelativizedClasses
