import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridWidth
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.FixedScaleDivision
import Mathlib.Data.Nat.Size

/-! # Short bit addresses for interpolation determinant and divider words -/

namespace RelativizedClasses

open PolynomialSystems

/-- A bound on the bit address, separating geometry from input coefficient width. -/
def interpolationAddressBudget (L W : ℕ) : ℕ := 6 * L + 7 + 2 * (W + 1).size

/-- The common word size accommodates all sample rows and the divider's
intermediate values. -/
theorem integerGrid_capacity {count sampleBits L W : ℕ} (hc : count ≤ 2 ^ L)
    (hs : sampleBits ≤ 2 ^ L * (W + 1)) :
    let width := integerGridDeterminantWidth count sampleBits
    let q := interpolationAddressBudget L W
    count + 1 ≤ 2 ^ q ∧ fixedScaleDivisionCapacity (width + 1) width < 2 ^ q := by
  intro width q
  let T := 2 ^ (2 * L)
  have hL : 2 ^ L ≤ T := Nat.pow_le_pow_right (by decide) (by omega)
  have hC : count * count ≤ T := by
    dsimp only [T]
    rw [Nat.mul_comm 2 L, pow_mul, pow_two]
    exact Nat.mul_le_mul hc hc
  have hW : 1 ≤ W + 1 := Nat.succ_pos _
  have hT : 1 ≤ T := Nat.two_pow_pos _
  have hScale : T ≤ T * (W + 1) := Nat.le_mul_of_pos_right _ hW
  have hSum : count + count * count + sampleBits ≤ 3 * (T * (W + 1)) := by
    have h₁ := hc.trans (hL.trans hScale)
    have h₂ := hC.trans hScale
    have h₃ := hs.trans (Nat.mul_le_mul_right _ hL)
    omega
  have hWidth : width ≤ 3 * (W + 1) * 2 ^ (3 * L) := by
    unfold width integerGridDeterminantWidth
    refine (Nat.mul_le_mul hSum hc).trans ?_
    dsimp only [T]
    rw [show 3 * L = 2 * L + L by omega, pow_add]
    apply le_of_eq
    ac_rfl
  have hSmall : 1 ≤ (W + 1) * 2 ^ (3 * L) := Nat.mul_pos hW (Nat.two_pow_pos _)
  have hWide : width + 3 ≤ 2 ^ (3 * L + 3) * (W + 1) := by
    calc
      _ ≤ 8 * ((W + 1) * 2 ^ (3 * L)) := by
        rw [Nat.mul_assoc] at hWidth
        omega
      _ = _ := by
        rw [pow_add]
        change 8 * ((W + 1) * 2 ^ (3 * L)) = 2 ^ (3 * L) * 8 * (W + 1)
        ac_rfl
  let H := (W + 1).size
  have hValue : W + 1 ≤ 2 ^ H := (Nat.size_le.mp le_rfl).le
  have hMagnitude : width + 3 ≤ 2 ^ (3 * L + 3 + H) := by
    rw [pow_add]
    exact hWide.trans (Nat.mul_le_mul_left _ hValue)
  refine ⟨?_, ?_⟩
  · have h' : count + 1 ≤ 2 ^ (L + 1) := by
      rw [pow_succ, Nat.mul_two]
      have hh := Nat.two_pow_pos L
      omega
    exact h'.trans (Nat.pow_le_pow_right (by decide) (by
      unfold q interpolationAddressBudget; omega))
  · have hCapacity : fixedScaleDivisionCapacity (width + 1) width ≤ (width + 3) ^ 2 := by
      unfold fixedScaleDivisionCapacity
      nlinarith [Nat.zero_le width, Nat.zero_le (width ^ 2)]
    refine (hCapacity.trans (Nat.pow_le_pow_left hMagnitude 2)).trans_lt ?_
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    unfold q interpolationAddressBudget H
    omega

end RelativizedClasses
