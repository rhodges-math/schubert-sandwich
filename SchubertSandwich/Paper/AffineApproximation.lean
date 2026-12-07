import SchubertSandwich.Paper.AffineCertificates
import SchubertSandwich.Paper.DyadicCenterAccuracy

/-! # Rational affine approximation on a dyadic source cube -/

namespace Sandwich

open CompactIncidence CubeCovers Encodings Complexity LinearProgramming Metric

/-- Polynomial-time center data give the value, Jacobian and Taylor bounds on each cube. -/
theorem cubeAffineApproximation_spec :
    (∀ (Z X : List Bool → List Bool) (P E : List Bool → ℕ),
      Z ∈ FP → X ∈ FP → UnaryFn P → UnaryFn E →
      (fun y => dyadicCenterTable (Z y) (P y) (E y) (X y)) ∈ FP) ∧
    ∀ (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
      (_hn : 2 ≤ inputDimension z) (p exponent : ℕ)
      (numerators : Fin (coordinateDimension (inputDimension z)) → ℤ),
      let n := inputDimension z
      let h := ((2 : ℝ) ^ p)⁻¹
      let εeval := h ^ 3
      let εaff := (coverBound n : ℝ) * h ^ 2 / 4
      let point := DataEncode.bitstringEncode (List.ofFn numerators)
      let q := fun i => (numerators i : ℝ) / (2 : ℝ) ^ exponent
      let data := dyadicCenterData z p exponent point
      let F := schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)
      h ≤ 1 / (1000 * coordinateDimension n * ((coverBound n : ℝ) + 1)) →
      cubeCenterTableValue n (dyadicCenterWorkingWidth z p exponent point)
        (dyadicCenterTable z p exponent point) = data ∧
        (∀ b, cubeAffinePrecision n p ≤ b ↔
          ((2 : ℝ) ^ b)⁻¹ ≤ εeval / Real.sqrt (coordinateDimension n : ℝ)) ∧
        ‖F q - data.realValue‖ ≤ εeval ∧
        ‖fderiv ℝ F q - data.realLinear‖ ≤ εeval ∧
        ∀ x ∈ closedBall q (h / 2), ‖F x - (data.realValue + data.realLinear (x - q))‖ ≤ εaff := by
  refine ⟨fun _ _ _ _ hZ hX hP hE => dyadicCenterTable_mem_FP hZ hP hE hX, ?_⟩
  intro z hz hb hn p exponent numerators
  dsimp only
  intro hsmall
  let n := inputDimension z
  let h := ((2 : ℝ) ^ p)⁻¹
  have hh : 0 < h := by dsimp only [h]; positivity
  have hp : ((2 : ℝ) ^ (3 * p))⁻¹ = h ^ 3 := by
    change ((2 : ℝ) ^ (3 * p))⁻¹ = (((2 : ℝ) ^ p)⁻¹) ^ 3
    rw [inv_pow, ← pow_mul, Nat.mul_comm]
  have hdata := dyadicCenterData_accurate z hz hb (by omega) p exponent numerators
  simp only [dyadicCubeEvalError, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat, hp] at hdata
  refine ⟨dyadicCenterTableValue_eq z p exponent _, ?_, hdata.1, hdata.2.1, ?_⟩
  · intro b
    rw [← hp]
    exact cubeAffinePrecision_le_iff n p b (by omega)
  · intro x hx
    rw [← sub_sub]
    exact (affine_error_on_closedBall _ _ _ _ _ _ (pow_nonneg hh.le 3) hdata.1 hdata.2.1 hx).trans
      (affine_mesh_error_lt (by omega : 0 < n) hh hsmall).le

end Sandwich
