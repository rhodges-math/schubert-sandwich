import SchubertSandwich.DyadicEvaluation.AngleDoubling
import SchubertSandwich.DyadicEvaluation.TrigBounds

/-!
# Integer angle doubling at a common denominator

The same double-angle polynomial acts on integer numerators and rational values. Each step
squares the common denominator, while a linear recurrence bounds numerator binary lengths.
-/

namespace DyadicEvaluation

/-- Doubling two fractions squares their common denominator. -/
theorem doubleAngle_quotient {K : Type*} [Field K] (s c d : K) (hd : d ≠ 0) :
    doubleAngle (s / d, c / d) =
      ((doubleAngle (s, c)).1 / d ^ 2, (doubleAngle (s, c)).2 / d ^ 2) := by
  ext <;> simp only [doubleAngle]
  · field_simp
  · field_simp

/-- Repeated integer doubling represents repeated rational doubling over a powered denominator. -/
theorem doubleAngles_int_quotient (k : ℕ) (p : ℤ × ℤ) (d : ℤ) (hd : d ≠ 0) :
    doubleAngles k ((p.1 : ℚ) / d, (p.2 : ℚ) / d) =
      (((doubleAngles k p).1 : ℚ) / (d : ℚ) ^ (2 ^ k),
        ((doubleAngles k p).2 : ℚ) / (d : ℚ) ^ (2 ^ k)) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  induction k with
  | zero => simp only [doubleAngles, pow_zero, pow_one]
  | succ k ih =>
    rw [doubleAngles, ih, doubleAngle_quotient _ _ _ (pow_ne_zero _ hd')]
    have hden : (d : ℚ) ^ (2 ^ (k + 1)) = ((d : ℚ) ^ (2 ^ k)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [hden]
    ext <;> simp only [doubleAngles, doubleAngle, Int.cast_mul, Int.cast_ofNat,
      Int.cast_sub, Int.cast_pow]

/-- The binary exponent budget for repeated integer doubling. -/
def doublingBudget (B : ℕ) : ℕ → ℕ
  | 0 => B
  | k + 1 => 2 * doublingBudget B k + 1

/-- Integer doubling budgets grow by less than a power-of-two factor. -/
theorem doublingBudget_lt (B k : ℕ) : doublingBudget B k < 2 ^ k * (B + 1) := by
  induction k with
  | zero => simp only [doublingBudget, pow_zero, one_mul]; omega
  | succ k ih =>
    rw [doublingBudget, pow_succ]
    nlinarith

/-- One integer double-angle step increases the binary exponent budget to `2B+1`. -/
theorem doubleAngle_abs_bound {p : ℤ × ℤ} {B : ℕ}
    (hs : |p.1| ≤ (2 : ℤ) ^ B) (hc : |p.2| ≤ (2 : ℤ) ^ B) :
    |(doubleAngle p).1| ≤ (2 : ℤ) ^ (2 * B + 1) ∧
      |(doubleAngle p).2| ≤ (2 : ℤ) ^ (2 * B + 1) := by
  have hp : (2 : ℤ) ^ (2 * B + 1) = 2 * ((2 : ℤ) ^ B) ^ 2 := by
    rw [show 2 * B + 1 = B + B + 1 by omega, pow_add, pow_add, pow_one]
    ring
  have hprod := mul_le_mul hs hc (abs_nonneg p.2) (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) B)
  constructor
  · norm_num only [doubleAngle, abs_mul]
    rw [hp]
    nlinarith
  · have h := abs_sub (p.2 ^ 2) (p.1 ^ 2)
    rw [abs_pow, abs_pow] at h
    have hs' := pow_le_pow_left₀ (abs_nonneg p.1) hs 2
    have hc' := pow_le_pow_left₀ (abs_nonneg p.2) hc 2
    change |p.2 ^ 2 - p.1 ^ 2| ≤ _
    rw [hp]
    nlinarith

/-- Repeated integer doubling respects the binary exponent recurrence. -/
theorem doubleAngles_abs_bound (k : ℕ) {p : ℤ × ℤ} {B : ℕ}
    (hs : |p.1| ≤ (2 : ℤ) ^ B) (hc : |p.2| ≤ (2 : ℤ) ^ B) :
    |(doubleAngles k p).1| ≤ (2 : ℤ) ^ doublingBudget B k ∧
      |(doubleAngles k p).2| ≤ (2 : ℤ) ^ doublingBudget B k := by
  induction k with
  | zero => exact ⟨hs, hc⟩
  | succ k ih => exact doubleAngle_abs_bound ih.1 ih.2

/-- The integer numerator of a bounded-angle sine or cosine approximation after four doublings. -/
def fullTrigNumerator (isSin : Bool) (p : ℤ) (t m : ℕ) : ℤ :=
  let pair := doubleAngles 4
    (trigNumerator true p (16 * t) m, trigNumerator false p (16 * t) m)
  if isSin then pair.1 else pair.2

/-- The full-angle numerator selects the corresponding component of the doubled integer pair. -/
theorem fullTrigNumerator_eq (isSin : Bool) (p : ℤ) (t m : ℕ) :
    fullTrigNumerator isSin p t m =
      if isSin then (doubleAngles 4
        (trigNumerator true p (16 * t) m, trigNumerator false p (16 * t) m)).1 else
        (doubleAngles 4
          (trigNumerator true p (16 * t) m, trigNumerator false p (16 * t) m)).2 := rfl

/-- The common denominator after four doublings of the scaled rational Taylor sums. -/
def fullTrigDenominator (t m : ℕ) : ℕ := arctanDenominator (16 * t) m ^ 16

/-- The powered denominator of the full-angle evaluator is positive. -/
theorem fullTrigDenominator_pos {t : ℕ} (ht : 0 < t) (m : ℕ) :
    0 < fullTrigDenominator t m :=
  Nat.pow_pos (arctanDenominator_pos (Nat.mul_pos (by decide) ht) m)

/-- The integer doubled pair divided by its common denominator gives the bounded-angle evaluator. -/
theorem fullTrigNumerator_div_denominator (isSin : Bool) (p : ℤ) {t : ℕ} (ht : 0 < t)
    (a : ℕ) :
    (fullTrigNumerator isSin p t (a + 9) : ℚ) / fullTrigDenominator t (a + 9) =
      if isSin then (trigApprox ((p : ℚ) / t) a).1 else
        (trigApprox ((p : ℚ) / t) a).2 := by
  have ht16 : 0 < 16 * t := Nat.mul_pos (by decide) ht
  have hd : (arctanDenominator (16 * t) (a + 9) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (arctanDenominator_pos ht16 (a + 9))
  have h := doubleAngles_int_quotient 4
    (trigNumerator true p (16 * t) (a + 9), trigNumerator false p (16 * t) (a + 9))
    (arctanDenominator (16 * t) (a + 9)) hd
  norm_num only [Nat.reducePow, Int.cast_natCast] at h
  rw [sinNumerator_div_denominator p ht16 (a + 9),
    cosNumerator_div_denominator p ht16 (a + 9)] at h
  have harg : (p : ℚ) / (16 * t : ℕ) = ((p : ℚ) / t) / 16 := by
    push_cast
    ring
  rw [harg] at h
  cases isSin
  · have hvalue := congrArg Prod.snd h
    simpa only [fullTrigNumerator, Bool.false_eq_true, ↓reduceIte, fullTrigDenominator,
      Nat.cast_pow, trigApprox] using hvalue.symm
  · have hvalue := congrArg Prod.fst h
    simpa only [fullTrigNumerator, ↓reduceIte, fullTrigDenominator,
      Nat.cast_pow, trigApprox] using hvalue.symm

/-- Scaling a binary-bounded denominator by sixteen requires four additional bits. -/
theorem sixteen_mul_le_two_pow {t L : ℕ} (ht : t ≤ 2 ^ L) : 16 * t ≤ 2 ^ (L + 4) := by
  calc
    16 * t ≤ 16 * 2 ^ L := Nat.mul_le_mul_left 16 ht
    _ = 2 ^ (L + 4) := by rw [pow_add]; norm_num; ring

/-- The four-doubling exponent recurrence fits a quadratic common signed-word budget. -/
theorem fullTrig_exponent_le (m L : ℕ) :
    doublingBudget (64 * (m + L + 5) ^ 2) 4 ≤
      64 * (8 * (m + L + 4) + 7 + 1) ^ 2 := by
  have h := doublingBudget_lt (64 * (m + L + 5) ^ 2) 4
  norm_num only [Nat.reducePow] at h
  have hsq : 0 < (m + L + 5) ^ 2 := Nat.pow_pos (by omega)
  nlinarith

/-- The doubled sine and cosine integer numerators have quadratic binary-length bounds. -/
theorem fullTrigNumerator_abs_le_two_pow (isSin : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (m : ℕ) :
    |fullTrigNumerator isSin p t m| ≤
      (2 : ℤ) ^ (64 * (8 * (m + L + 4) + 7 + 1) ^ 2) := by
  have hp' : |p| ≤ (2 : ℤ) ^ (L + 4) :=
    hp.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hs := trigNumerator_abs_le_two_pow true hp' (sixteen_mul_le_two_pow ht) m
  have hc := trigNumerator_abs_le_two_pow false hp' (sixteen_mul_le_two_pow ht) m
  have heq : m + (L + 4) + 1 = m + L + 5 := by omega
  rw [heq] at hs hc
  have h := doubleAngles_abs_bound 4
    (p := (trigNumerator true p (16 * t) m, trigNumerator false p (16 * t) m))
    (B := 64 * (m + L + 5) ^ 2) hs hc
  have hpower : (2 : ℤ) ^ doublingBudget (64 * (m + L + 5) ^ 2) 4 ≤
      (2 : ℤ) ^ (64 * (8 * (m + L + 4) + 7 + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (fullTrig_exponent_le m L)
  rw [fullTrigNumerator_eq]
  cases isSin
  · exact h.2.trans hpower
  · exact h.1.trans hpower

/-- The powered common denominator of the bounded-angle evaluator has quadratic binary length. -/
theorem fullTrigDenominator_le_two_pow {t L : ℕ} (ht : t ≤ 2 ^ L) (m : ℕ) :
    fullTrigDenominator t m ≤ 2 ^ (64 * (8 * (m + L + 4) + 7 + 1) ^ 2) := by
  have hd := trigDenominator_le_two_pow (sixteen_mul_le_two_pow ht) m
  have heq : m + (L + 4) + 1 = m + L + 5 := by omega
  rw [heq] at hd
  have hexp : 64 * (m + L + 5) ^ 2 * 16 ≤
      64 * (8 * (m + L + 4) + 7 + 1) ^ 2 := by
    nlinarith [Nat.zero_le ((m + L + 5) ^ 2)]
  calc
    fullTrigDenominator t m ≤ (2 ^ (64 * (m + L + 5) ^ 2)) ^ 16 :=
      Nat.pow_le_pow_left hd 16
    _ = 2 ^ (64 * (m + L + 5) ^ 2 * 16) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

end DyadicEvaluation
