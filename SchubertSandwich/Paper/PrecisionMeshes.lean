import SchubertSandwich.Paper.SamplingGrids

/-! # Exact dyadic mesh selection

The target mesh is the cube of the selected source mesh. The affine enclosure
error is a fixed multiple of the square of the source mesh.
-/

namespace Sandwich

/-- The common target mesh and evaluation tolerance are exactly the source mesh cubed. -/
theorem targetMesh_eq_sourceCube (n s : ℕ) :
    (targetMesh n s : ℝ) = (sourceMesh n s : ℝ) ^ 3 := by
  rw [targetMesh_cast, sourceMesh_cast, targetPrecision, Nat.mul_comm 3, pow_mul, inv_pow]

/-- The integer enclosure-error numerator is exact at the common denominator. -/
theorem predicate_error_rational (n s : ℕ) :
    (coverBound n : ℚ) * (sourceMesh n s) ^ 2 / 4 =
      (predicateErrorNum n s : ℚ) / predicateDenominator n s := by
  have hN := sourcePrecision_le_targetPrecision n s
  simp only [sourceMesh, predicateErrorNum, predicateDenominator, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_mul, pow_add, pow_sub₀ (2 : ℚ) (by norm_num) hN]
  field_simp
  ring

end Sandwich
