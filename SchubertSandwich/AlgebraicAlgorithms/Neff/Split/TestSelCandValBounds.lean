import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestSelCandValLem
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandArm1
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandBounds1
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandBounds2
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandRowInt

/-! # Candidate bank: bounds on the register values of one slot -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

/-! ## Power bounds -/

/-- Multiplying integers with two power-of-two magnitude bounds adds their exponents. -/
theorem abs_mul_pow {x y : ℤ} {a b : ℕ} (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) :
    |x * y| ≤ 2 ^ (a + b) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

/-- Adding integers with a common magnitude bound needs one more bit. -/
theorem abs_add_pow {x y : ℤ} {a : ℕ} (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ a) :
    |x + y| ≤ 2 ^ (a + 1) := by
  rw [pow_succ]
  calc |x + y| ≤ |x| + |y| := abs_add_le _ _
    _ ≤ 2 ^ a * 2 := by linarith

/-- Subtracting integers with a common magnitude bound needs one more bit. -/
theorem abs_sub_pow {x y : ℤ} {a : ℕ} (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ a) :
    |x - y| ≤ 2 ^ (a + 1) := by
  rw [sub_eq_add_neg]
  exact abs_add_pow hx (by rwa [abs_neg])

/-- An absolute-value bound is preserved when its power-of-two exponent increases. -/
theorem abs_pow_mono {x : ℤ} {a b : ℕ} (hx : |x| ≤ 2 ^ a) (h : a ≤ b) : |x| ≤ 2 ^ b :=
  hx.trans (pow_le_pow_right₀ (by norm_num) h)

/-- Casting a bounded natural to an integer preserves the magnitude bound. -/
theorem abs_natCast_pow {n a : ℕ} (h : n ≤ 2 ^ a) : |(n : ℤ)| ≤ 2 ^ a := by
  rw [Int.abs_natCast]
  exact_mod_cast h

/-! ## Slot parameters -/

/-- The positive shift exponent is bounded by the radius exponent plus one. -/
theorem slotEp_le (q d r c s : ℕ) : slotEp q d r c s ≤ r + 1 := by
  have := min_le_right ((s / 16 - 1) / 2 ^ q) (r + c + d + 1)
  unfold slotEp slotE
  omega

/-- The negative shift exponent is bounded by the clearance plus degree. -/
theorem slotEm_le (q d r c s : ℕ) : slotEm q d r c s ≤ c + d := by
  unfold slotEm
  omega

/-- The slot's quotient row has its successor at most the polynomial degree. -/
theorem slotJ_succ_le {q d : ℕ} (s : ℕ) (hd : 1 ≤ d) : slotJ q d s + 1 ≤ d := by
  unfold slotJ
  omega

/-- The fixed floor width and its two extra bits fit the modular word size. -/
theorem candFloorWidth_room {q : ℕ} (hq : 7 ≤ q) : candFloorWidth q + 2 < 2 ^ q := by
  unfold candFloorWidth
  have h1 : 2 ^ (q / 2 - 2) ≤ 2 ^ (q - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ q = 2 ^ (q - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have h3 : 2 ^ 5 ≤ 2 ^ (q - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ## The root registers -/

section Root

variable {rec : GaussianScaledPolynomial} {q d r c w s : ℕ}
  (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w)
include hdeg hfit

/-- Each coefficient of the first shifted component fits the Cramer numerator bound. -/
theorem cU_coeff_bound (i : ℕ) : |(cU rec q d r c s).coeff i| ≤ 2 ^ candNbits d r c w := by
  refine abs_pow_mono (shiftComp_coeff_bound (r := r) (c := c) hdeg hfit ?_ ?_ false i) ?_
  · have := slotEp_le q d r c s; omega
  · have := slotEm_le q d r c s; omega
  · unfold candNbits; omega

/-- Every coefficient of an integer remainder numerator fits the candidate Cramer bound. -/
theorem cNum_bound (i k : ℕ) :
    |(integerRemainderNumerator (cU rec q d r c s) (cV rec q d r c s) i (2 * d)).coeff k| ≤
      2 ^ candNbits d r c w := by
  refine shiftComp_numerator_bound (r := r) (c := c) hdeg hfit ?_ ?_ i k
  · have := slotEp_le q d r c s; omega
  · have := slotEm_le q d r c s; omega

/-- Every determinant of a shifted-component remainder frame fits the determinant bit budget. -/
theorem cDet_bound (i : ℕ) :
    |(integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) i (2 * d)).det| ≤
      2 ^ candDbits d r c w := by
  refine shiftComp_det_bound (r := r) (c := c) hdeg hfit ?_ ?_ i
  · have := slotEp_le q d r c s; omega
  · have := slotEm_le q d r c s; omega

/-- The first row's preceding coefficient fits the numerator budget, including the default zero. -/
theorem cv1_bound : |cv1 rec q d r c s| ≤ 2 ^ candNbits d r c w := by
  unfold cv1
  split_ifs
  · simp
  · exact cNum_bound hdeg hfit _ _

/-- The first row's leading coefficient slot fits the numerator budget. -/
theorem cv2_bound : |cv2 rec q d r c s| ≤ 2 ^ candNbits d r c w := cNum_bound hdeg hfit _ _

/-- The second row's preceding coefficient slot fits the same budget, including at the degree
endpoint. -/
theorem cv4_bound : |cv4 rec q d r c s| ≤ 2 ^ candNbits d r c w := by
  unfold cv4
  split_ifs
  · exact cU_coeff_bound hdeg hfit _
  · exact cNum_bound hdeg hfit _ _

/-- The second row's leading coefficient slot fits the same budget, including at the degree
endpoint. -/
theorem cv5_bound : |cv5 rec q d r c s| ≤ 2 ^ candNbits d r c w := by
  unfold cv5
  split_ifs
  · exact cU_coeff_bound hdeg hfit _
  · exact cNum_bound hdeg hfit _ _

/-- The square of the product of the leading slots fits four times the numerator bit budget. -/
theorem cv11_bound : |cv11 rec q d r c s| ≤ 2 ^ (4 * candNbits d r c w) := by
  have h10 : |cv10 rec q d r c s| ≤ 2 ^ (candNbits d r c w + candNbits d r c w) :=
    abs_mul_pow (cv2_bound hdeg hfit) (cv5_bound hdeg hfit)
  exact abs_pow_mono (abs_mul_pow h10 h10) (by omega)

/-- The shifted displacement numerator fits four numerator budgets and its shift allowance. -/
theorem cv16_bound :
    |cv16 rec q d r c s| ≤ 2 ^ (4 * candNbits d r c w + r + c + d + 2) := by
  set N := candNbits d r c w
  have h7 : |cv7 rec q d r c s| ≤ 2 ^ (N + N) := abs_mul_pow (cv1_bound hdeg hfit)
    (cv5_bound hdeg hfit)
  have h8 : |cv8 rec q d r c s| ≤ 2 ^ (N + N) := abs_mul_pow (cv4_bound hdeg hfit)
    (cv2_bound hdeg hfit)
  have h9 : |cv9 rec q d r c s| ≤ 2 ^ (N + N + 1) := abs_sub_pow h7 h8
  have h10 : |cv10 rec q d r c s| ≤ 2 ^ (N + N) :=
    abs_mul_pow (cv2_bound hdeg hfit) (cv5_bound hdeg hfit)
  have h12 : |cv12 rec q d r c s| ≤ 2 ^ (N + N + 1 + (N + N)) := abs_mul_pow h9 h10
  have hEm : |((1 * 2 ^ slotEm q d r c s : ℕ) : ℤ)| ≤ 2 ^ (c + d) := by
    refine abs_natCast_pow ?_
    rw [one_mul]
    exact Nat.pow_le_pow_right (by norm_num) (slotEm_le q d r c s)
  have h13 : |cv13 rec q d r c s| ≤ 2 ^ (N + N + 1 + (N + N) + (c + d)) := abs_mul_pow h12 hEm
  have hEp : |((d * 2 ^ slotEp q d r c s : ℕ) : ℤ)| ≤ 2 ^ (d + (r + 1)) := by
    refine abs_natCast_pow ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self).le
      (Nat.pow_le_pow_right (by norm_num) (slotEp_le q d r c s))
  have h14 : |cv14 rec q d r c s| ≤ 2 ^ (4 * N + (d + (r + 1))) :=
    abs_mul_pow (cv11_bound hdeg hfit) hEp
  have hσ : |sigmaVal s| ≤ 2 ^ 0 := by
    unfold sigmaVal
    split_ifs <;> norm_num
  have h15 : |cv15 rec q d r c s| ≤ 2 ^ (4 * N + (d + (r + 1)) + 0) := abs_mul_pow h14 hσ
  have := abs_add_pow (abs_pow_mono h13 (show _ ≤ 4 * N + r + c + d + 1 by omega))
    (abs_pow_mono h15 (show _ ≤ 4 * N + r + c + d + 1 by omega))
  exact this

/-- The shifted displacement denominator fits four numerator budgets and the clearance allowance. -/
theorem cv17_bound :
    |cv17 rec q d r c s| ≤ 2 ^ (4 * candNbits d r c w + (c + d + 1)) := by
  refine abs_mul_pow (cv11_bound hdeg hfit) (abs_natCast_pow ?_)
  rw [one_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by have := slotEm_le q d r c s; omega)

omit hdeg in
/-- The signed next-to-leading coefficient used for the mean fits the input width. -/
theorem cv20_bound : |cv20 rec q d r c s| ≤ 2 ^ w := by
  unfold cv20
  rw [zero_mul, Nat.cast_zero, zero_sub, abs_neg, Int.abs_eq_natAbs]
  have h := hfit.2 (d - 1) (by omega)
  unfold gaussianNumeratorNorm at h
  exact_mod_cast (Nat.le_add_right _ _).trans h

omit hdeg hfit in
/-- The denominator for the half mean is positive at positive degree. -/
theorem cv21_pos (hd : 1 ≤ d) : 0 < cv21 rec q d r c s := by
  unfold cv21
  have := rec.denominator_pos
  positivity

omit hdeg in
/-- The denominator for the half mean fits the input width plus the degree allowance. -/
theorem cv21_bound : |cv21 rec q d r c s| ≤ 2 ^ (w + (d + 1)) := by
  refine abs_mul_pow (abs_natCast_pow hfit.1) (abs_natCast_pow ?_)
  rw [pow_add, pow_one]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le

end Root

end RelativizedClasses
