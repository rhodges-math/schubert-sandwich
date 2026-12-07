import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # Logarithmic address bounds with unreduced determinant factors -/

namespace RelativizedClasses

open Complexity

/-- A common upper bound for the magnitude bits at each level of the common-factor tree. -/
def gcdTreeRegisterBits (size initialBits level : ℕ) : ℕ :=
  (2 * (size + 1)) ^ level * (initialBits + size + 1)

/-- One coefficient numerator and exact determinant fit the next level's bound. -/
theorem remainderBits_le_nextGcdTreeBits (size initialBits level : ℕ) :
    remainderNumeratorBits size (gcdTreeRegisterBits size initialBits level) ≤
      gcdTreeRegisterBits size initialBits (level + 1) := by
  let B := gcdTreeRegisterBits size initialBits level
  have hB : size ≤ B := by
    refine (show size ≤ initialBits + size + 1 by omega).trans ?_
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by positivity))
  have he : remainderNumeratorBits size B = (size + 1) * (size + B) := by
    unfold remainderNumeratorBits remainderDeterminantBits
    ring
  calc
    _ = (size + 1) * (size + B) := he
    _ ≤ (2 * (size + 1)) * B := by
      rw [show (2 * (size + 1)) * B = (size + 1) * (B + B) by ring]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hB B)
    _ = _ := by unfold B gcdTreeRegisterBits; rw [pow_succ']; ring

end RelativizedClasses
