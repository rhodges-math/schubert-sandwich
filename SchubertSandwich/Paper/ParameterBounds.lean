import SchubertSandwich.Paper.DiscrepancyParameters
import Mathlib.Tactic.Positivity

/-! # Integer bit budgets for the sampling parameters

Elementary power-of-two bounds control the coefficient slots, derivative constant and
scalar precision factors without evaluating any transcendental value.
-/

namespace Sandwich

/-- The coordinate dimension is positive at positive rank. -/
theorem coordinateDimension_pos {n : ℕ} (hn : 0 < n) : 0 < coordinateDimension n := by
  unfold coordinateDimension
  positivity

/-- The dimension is at most its own power of two, including dimension zero. -/
theorem coordinateDimension_le_two_pow (n : ℕ) :
    coordinateDimension n ≤ 2 ^ coordinateDimension n :=
  (coordinateDimension n).lt_two_pow_self.le

/-- An elementary bound on the number of bits of the coefficient cap. -/
theorem coefficientCap_le_two_pow_budget (n : ℕ) :
    coefficientCap n ≤ 2 ^ (2 * coordinateDimension n ^ 2) := by
  unfold coefficientCap
  calc
    _ ≤ (2 ^ (2 * coordinateDimension n)) ^ coordinateDimension n :=
      pow_le_pow_left₀ (Nat.zero_le _)
        ((coordinateDimension n).lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))) _
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- The coefficient cap fits in the reserved multiplicity-slot bits. -/
theorem coefficientCap_le_two_pow_slotBits (n : ℕ) : coefficientCap n ≤ 2 ^ slotBits n :=
  Nat.le_pow_clog (by norm_num) _

/-- The coefficient-cap slot family is never empty. -/
theorem one_le_coefficientCap (n : ℕ) : 1 ≤ coefficientCap n := by
  by_cases hd : coordinateDimension n = 0
  · simp [coefficientCap, hd]
  · have hpos : 0 < coordinateDimension n ^ coordinateDimension n :=
      pow_pos (by omega) _
    exact hpos

/-- The enlarged integer derivative bound is positive at positive rank. -/
theorem coverBound_pos {n : ℕ} (hn : 0 < n) : 0 < coverBound n := by
  unfold coverBound
  exact Nat.mul_pos (by norm_num) (pow_pos (coordinateDimension_pos hn) _)

/-- Adding one to the derivative bound costs one extra guard bit. -/
theorem coverBound_succ_le_two_pow (n : ℕ) :
    coverBound n + 1 ≤ 2 ^ (28 + 4 * coordinateDimension n) := by
  have hd := coordinateDimension_le_two_pow n
  have hbound : coverBound n ≤ 2 ^ (20 + 3 * coordinateDimension n) := by
    unfold coverBound
    calc
      _ ≤ 2 ^ 20 * (2 ^ coordinateDimension n) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (pow_le_pow_left₀ (Nat.zero_le _) hd _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hone : 1 ≤ 2 ^ (20 + 3 * coordinateDimension n) := by
    have hpos : 0 < (2 : ℕ) ^ (20 + 3 * coordinateDimension n) := by positivity
    omega
  calc
    coverBound n + 1 ≤ 2 ^ (20 + 3 * coordinateDimension n + 1) := by
      rw [pow_succ]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The dyadic source mesh refines the target box radius. -/
theorem targetRadiusExponent_le_sourcePrecision (n s : ℕ) :
    Nat.clog 2 (100 * n) ≤ sourcePrecision n s :=
  (sourcePrecision_admissible n s).2.1

/-- The exact mesh exponent covers the dimension guard used to rescale coefficients. -/
theorem sourcePrecision_ge_dimension (n s : ℕ) :
    coordinateDimension n + 3 ≤ sourcePrecision n s := by
  by_cases hn : n = 0
  · subst n
    have h := sourcePrecision_ge_five 0 s
    change 3 ≤ sourcePrecision 0 s
    omega
  · have hdim := descriptionOverhead_ge_dimension (Nat.pos_of_ne_zero hn)
    have hd := coordinateDimension_pos (Nat.pos_of_ne_zero hn)
    have hm := (sourcePrecision_admissible n s).2.2.2
    omega

/-- The target precision is at least the source precision. -/
theorem sourcePrecision_le_targetPrecision (n s : ℕ) :
    sourcePrecision n s ≤ targetPrecision n s := by
  unfold targetPrecision
  omega

/-- The target mesh refines the exact dyadic target-box side length. -/
theorem targetSideExponent_le_targetPrecision (n s : ℕ) :
    Nat.clog 2 (100 * n) - 1 ≤ targetPrecision n s := by
  exact (Nat.sub_le _ _).trans ((targetRadiusExponent_le_sourcePrecision n s).trans
    (sourcePrecision_le_targetPrecision n s))

end Sandwich
