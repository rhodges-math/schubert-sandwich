import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivisionSize

/-! # Cubic depth and polynomial width of the low-digit Hasse circuit -/

namespace RelativizedClasses

/-- The numerator uses one balanced product and one balanced sum. -/
theorem chartHasseNumeratorSchedule_depth (q count base order : ℕ) :
    (chartHasseNumeratorSchedule q count base order).depth =
      3 + q * (2 + q * (2 * q + 9)) + q * (2 * q + 9) := by
  change ((0 + (1 + (wordProductBank q q).depth)) + (1 + (wordSumSchedule q).depth)) + 1 = _
  rw [wordProductBank_depth, wordSumSchedule_depth]
  ring

/-- The shift mask does not add any registers to the product and sum circuits. -/
theorem chartHasseNumeratorSchedule_width_le (q count base order : ℕ) :
    (chartHasseNumeratorSchedule q count base order).width ≤ 2 ^ (6 * q + 4) := by
  let n := 2 ^ q
  change max (max (max (n * n) (n * n * (wordProductBank q q).width))
    (n * (wordSumSchedule q).width)) (n * n) ≤ _
  have hSquare : n * n ≤ 2 ^ (6 * q + 4) := by
    dsimp only [n]
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hProduct : n * n * (wordProductBank q q).width ≤ 2 ^ (6 * q + 4) := by
    refine (Nat.mul_le_mul_left (n * n) (wordProductBank_width_le q q)).trans_eq ?_
    dsimp only [n]
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  have hSum : n * (wordSumSchedule q).width ≤ 2 ^ (6 * q + 4) := by
    change n * (n * (carryAdderSchedule q).width) ≤ _
    refine (Nat.mul_le_mul_left n (Nat.mul_le_mul_left n (carryAdder_width_le q))).trans ?_
    dsimp only [n]
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact max_le (max_le (max_le hSquare hProduct) hSum) hSquare

/-- The complete chart Hasse circuit has cubic depth in the address width. -/
theorem chartRadixHasseSchedule_depth (q count base order width : ℕ) :
    (chartRadixHasseSchedule q count base order width).depth =
      66 + 2 * (q * (2 + q * (2 * q + 9))) + q * (2 * q + 9) +
        q * (39 + q * (15 + 2 * q)) := by
  have hFactorial : (factorialWordSchedule q order).depth = 1 + (wordProductBank q q).depth := by
    change 0 + (1 + (wordProductBank q q).depth) = _
    exact Nat.zero_add _
  rw [(chartRadixHasseSchedule_size q count base order width).2.2.1,
    chartHasseNumeratorSchedule_depth, hFactorial, wordProductBank_depth,
    parallelDivisionSchedule_depth]
  ring

/-- All coefficient slots share the same small register bound, including the carried numerator
bank. -/
theorem chartRadixHasseSchedule_width_le (q count base order width : ℕ) :
    (chartRadixHasseSchedule q count base order width).width ≤ 2 ^ (6 * q + 6) := by
  let n := 2 ^ q
  have hNum := (chartHasseNumeratorSchedule_width_le q count base order).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 6 * q + 4 ≤ 6 * q + 6))
  have hSquare : n * n ≤ 2 ^ (4 * q + 4) := by
    dsimp only [n]
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hFactorial : (factorialWordSchedule q order).width ≤ 2 ^ (4 * q + 4) := by
    change max 0 (wordProductBank q q).width ≤ _
    exact max_le (Nat.zero_le _) ((wordProductBank_width_le q q).trans_eq (by congr 1; omega))
  have hCarry : (factorialWordSchedule q order).width + n * n ≤ 2 ^ (6 * q + 6) := by
    refine (Nat.add_le_add hFactorial hSquare).trans ?_
    rw [← Nat.two_mul, ← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hDivision : n * (parallelDivisionSchedule q width).width ≤ 2 ^ (6 * q + 6) := by
    refine (Nat.mul_le_mul_left n (parallelDivisionSchedule_width_le q width)).trans_eq ?_
    dsimp only [n]
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [(chartRadixHasseSchedule_size q count base order width).2.2.2]
  exact max_le (max_le (max_le hNum hCarry) hDivision)
    (hSquare.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end RelativizedClasses
