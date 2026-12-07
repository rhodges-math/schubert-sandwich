import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.DetSchedule
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Width and depth of the determinant circuit -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses PolynomialSystems WithinExponent

private theorem matrixBitWidth_power (q : ℕ) : matrixBitWidth q = 2 ^ (3 * q) := by
  unfold matrixBitWidth
  rw [← Nat.pow_add, ← Nat.pow_add]
  congr 1
  omega

/-- Modular subtraction fits within `2 ^ (2 * q + 4)` registers. -/
theorem subtractWidth_le (q : ℕ) : (wordSubtractSchedule q).width ≤ 2 ^ (2 * q + 4) := by
  let N := 2 ^ q
  change max (max (2 * N) (carryWidth N)) N ≤ _
  have hCarry := carry_inputs_le_width (n := N) (Nat.two_pow_pos q)
  have hN : N ≤ 2 * N := by omega
  rw [max_eq_right hCarry, max_eq_left (hN.trans hCarry)]
  change 7 * (2 * N * N) ≤ _
  calc
    _ = 14 * (N * N) := by ring
    _ ≤ 16 * (N * N) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by
      dsimp only [N]
      rw [← Nat.pow_add, show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]
      congr 1
      omega

private theorem momentGrid_width_le (q n : ℕ) : (berkowitzMomentGrid q n).width ≤ 2 ^
    (9 * q + 6) := by
  have hBank : WithinExponent (7 * q + 5) (momentGridBank q).width :=
    (matrixProductBank_width_le q (q + 1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hCore : WithinExponent (9 * q + 5) (momentGridCore q).width :=
    ((hN.mul hN).mul hBank).mono (by omega)
  have hBit : WithinExponent (9 * q + 5) (matrixBitWidth q) := by
    rw [matrixBitWidth_power]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change max (matrixBitWidth q) ((momentGridCore q).width + matrixBitWidth q) ≤ _
  apply max_le (hBit.mono (by omega))
  have h := hCore.add hBit
  simpa only [max_self, Nat.add_assoc] using h

private theorem columnGrid_width_le (q n : ℕ) : (berkowitzColumnGrid q n).width ≤ 2 ^
    (9 * q + 6) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hSub : WithinExponent (2 * q + 4) (wordSubtractSchedule q).width := subtractWidth_le q
  have h := ((hN.mul hN).mul hSub).mono (by omega : q + q + (2 * q + 4) ≤ 9 * q + 6)
  exact max_le (momentGrid_width_le q n) h

/-- All determinant address words fit a linear number of bits in the width exponent. -/
theorem berkowitzDeterminantSchedule_width_le (q n : ℕ) :
    (berkowitzDeterminantSchedule q n).width ≤ 2 ^ (9 * q + 6) := by
  have hBank := (matrixProductBank_width_le q q).trans (Nat.pow_le_pow_right (by decide)
    (by omega : q + 6 * q + 4 ≤ 9 * q + 6))
  have hCoeff : (berkowitzCoefficientBank q n).width ≤ 2 ^ (9 * q + 6) :=
    max_le (columnGrid_width_le q n) hBank
  unfold berkowitzDeterminantSchedule
  by_cases h : Even n
  · rw [ite_eq_left h]
    exact max_le hCoeff (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [ite_eq_right h]
    exact max_le hCoeff ((subtractWidth_le q).trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The depth is bounded by the two parallel matrix banks and two word
subtractions. All other layers route registers. -/
theorem berkowitzDeterminantSchedule_depth_le (q n : ℕ) :
    (berkowitzDeterminantSchedule q n).depth ≤
      (2 * q + 1) * (6 + 2 * (q * (2 * q + 9))) + 2 * (wordSubtractSchedule q).depth + 4 := by
  let A := 6 + 2 * (q * (2 * q + 9))
  let B := (wordSubtractSchedule q).depth
  have h₁ : (momentGridBank q).depth = (q + 1) * A := matrixProductBank_depth _ _
  have h₂ : (matrixProductBank q q).depth = q * A := matrixProductBank_depth _ _
  have hMul : (2 * q + 1) * A = (q + 1) * A + q * A := by ring
  have h (tail : LayerSchedule) (ht : tail.depth ≤ B) :
      ((berkowitzCoefficientBank q n).routeInto tail (determinantReadGate q n)).depth ≤
        (2 * q + 1) * A + 2 * B + 4 := by
    change 0 + (1 + (momentGridBank q).depth) + (1 + B) + (1 + (matrixProductBank q q).depth) +
      (1 + tail.depth) ≤ _
    rw [h₁, h₂, hMul]
    omega
  apply h
  split
  · exact Nat.zero_le _
  · exact le_rfl

end PolynomialSystems.Berkowitz
