import SchubertSandwich.DyadicEvaluation.PhaseFP
import SchubertSandwich.DyadicEvaluation.Rotations.AngularJets

/-!
# Common integer denominators for angular jets

The rational sine and cosine phase outputs share a denominator. Multiplying it by the square
of the Machin denominator clears the angular-frequency factors in both derivative orders.
-/

namespace DyadicEvaluation

open RationalRotations

/-- A common denominator for the value and first two angular derivatives. -/
def angularDenominator (t a : ℕ) : ℕ :=
  piDenominator (a + 13) ^ 2 * phaseDenominator t (a + 8)

/-- The integer numerator array of a sine or cosine angular jet. -/
def angularNumeratorJet (isSin : Bool) (p : ℤ) (t a : ℕ) : SecondJet Unit ℤ :=
  let P := piNumerator (a + 13)
  let D := (piDenominator (a + 13) : ℤ)
  let S := phaseNumerator true p t (a + 8)
  let C := phaseNumerator false p t (a + 8)
  if isSin then ⟨S * D ^ 2, fun _ => 2 * P * C * D, fun _ _ => -4 * P ^ 2 * S⟩
  else ⟨C * D ^ 2, fun _ => -2 * P * S * D, fun _ _ => -4 * P ^ 2 * C⟩

/-- A positive input denominator gives a positive angular denominator. -/
theorem angularDenominator_pos {t : ℕ} (ht : 0 < t) (a : ℕ) :
    0 < angularDenominator t a :=
  Nat.mul_pos (Nat.pow_pos (piDenominator_pos _)) (phaseDenominator_pos ht _)

/-- The angular frequency uses the same Machin integers as the cleared derivative array. -/
theorem angularFrequencyApprox_eq (a : ℕ) :
    angularFrequencyApprox a =
      2 * (piNumerator (a + 13) : ℚ) / piDenominator (a + 13) := by
  rw [angularFrequencyApprox, piDyadicApprox,
    show a + 8 + 5 = a + 13 by omega, ← piNumerator_div_denominator]
  ring

/-- Dividing the integer angular array gives the certified rational derivative array. -/
theorem angularNumeratorJet_div_denominator (isSin : Bool) (p : ℤ) {t : ℕ}
    (ht : 0 < t) (a : ℕ) :
    (angularNumeratorJet isSin p t a).map
      (fun n : ℤ => (n : ℚ) / angularDenominator t a) =
        if isSin then angularSinJet ((p : ℚ) / t) a else angularCosJet ((p : ℚ) / t) a := by
  have hD : (piDenominator (a + 13) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (piDenominator_pos (a + 13))
  have hE : (phaseDenominator t (a + 8) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (phaseDenominator_pos ht (a + 8))
  have hS := phaseNumerator_div_denominator true p ht (a + 8)
  have hC := phaseNumerator_div_denominator false p ht (a + 8)
  simp only [↓reduceIte, Bool.false_eq_true] at hS hC
  cases isSin <;> ext <;>
    simp only [angularNumeratorJet, Bool.false_eq_true, ↓reduceIte, SecondJet.map,
      angularSinJet, angularCosJet, angularDenominator, Nat.cast_mul, Nat.cast_pow,
      Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast,
      ← hS, ← hC, angularFrequencyApprox_eq] <;>
    field_simp <;> ring

/-- A polynomial binary-length budget for angular derivative numerators and denominators. -/
def angularBitBudget (a L : ℕ) : ℕ :=
  phaseWordWidth (a + 8) L + 512 * (a + 14) ^ 2 + 3

private theorem angular_integer_product_bound {P D V M N : ℤ}
    (hP : |P| ≤ M) (hD : |D| ≤ M) (hV : |V| ≤ N) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    |V * D ^ 2| ≤ 4 * M ^ 2 * N ∧ |2 * P * V * D| ≤ 4 * M ^ 2 * N ∧
      |4 * P ^ 2 * V| ≤ 4 * M ^ 2 * N := by
  have hD2 : |D| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg D) hD 2
  have hP2 : |P| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg P) hP 2
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_pow]
    calc
      _ ≤ N * M ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hN (sq_nonneg M)]
  · norm_num only [abs_mul]
    calc
      _ ≤ 2 * M * N * M := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hN (sq_nonneg M)]
  · norm_num only [abs_mul, abs_pow]
    gcongr

/-- Every cleared angular derivative numerator has polynomial binary length. -/
theorem angularNumeratorJet_abs_le (isSin : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a : ℕ) :
    |(angularNumeratorJet isSin p t a).value| ≤ (2 : ℤ) ^ angularBitBudget a L ∧
      (∀ i, |(angularNumeratorJet isSin p t a).first i| ≤
        (2 : ℤ) ^ angularBitBudget a L) ∧
      (∀ i j, |(angularNumeratorJet isSin p t a).second i j| ≤
        (2 : ℤ) ^ angularBitBudget a L) := by
  have hP := piNumerator_abs_le_two_pow (a + 13)
  have hD : |(piDenominator (a + 13) : ℤ)| ≤ (2 : ℤ) ^ (256 * (a + 14) ^ 2) := by
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
    have h := piDenominator_le_two_pow (a + 13)
    have hexp : 64 * (a + 13 + 1) ^ 2 ≤ 256 * (a + 14) ^ 2 := by
      rw [show a + 13 + 1 = a + 14 by omega]
      omega
    exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide) hexp)
  have hS := angular_integer_product_bound hP hD (phaseNumerator_abs_le true hp ht (a + 8))
    (by positivity) (by positivity)
  have hC := angular_integer_product_bound hP hD (phaseNumerator_abs_le false hp ht (a + 8))
    (by positivity) (by positivity)
  have hbound : 4 * ((2 : ℤ) ^ (256 * (a + 14) ^ 2)) ^ 2 *
      2 ^ phaseWordWidth (a + 8) L ≤ 2 ^ angularBitBudget a L := by
    have hexp : 2 + 256 * (a + 14) ^ 2 * 2 + phaseWordWidth (a + 8) L ≤
        angularBitBudget a L := by
      unfold angularBitBudget
      omega
    have heq : 4 * ((2 : ℤ) ^ (256 * (a + 14) ^ 2)) ^ 2 *
        2 ^ phaseWordWidth (a + 8) L =
        2 ^ (2 + 256 * (a + 14) ^ 2 * 2 + phaseWordWidth (a + 8) L) := by
      rw [← pow_mul, pow_add, pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num]
    exact heq.le.trans (pow_le_pow_right₀ (by norm_num) hexp)
  cases isSin
  · refine ⟨hC.1.trans hbound, fun _ => ?_, fun _ _ => ?_⟩
    · simpa only [angularNumeratorJet, Bool.false_eq_true, ↓reduceIte, neg_mul, abs_neg]
        using hS.2.1.trans hbound
    · simpa only [angularNumeratorJet, Bool.false_eq_true, ↓reduceIte, neg_mul, abs_neg]
        using hC.2.2.trans hbound
  · refine ⟨hS.1.trans hbound, fun _ => hC.2.1.trans hbound, fun _ _ => ?_⟩
    simpa only [angularNumeratorJet, ↓reduceIte, neg_mul, abs_neg]
      using hS.2.2.trans hbound

/-- Clearing the squared frequency preserves a polynomial denominator-length bound. -/
theorem angularDenominator_le {t L : ℕ} (ht : t ≤ 2 ^ L) (a : ℕ) :
    angularDenominator t a ≤ 2 ^ angularBitBudget a L := by
  have hD := piDenominator_le_two_pow (a + 13)
  have hE := phaseDenominator_le ht (a + 8)
  calc
    angularDenominator t a ≤ (2 ^ (64 * (a + 13 + 1) ^ 2)) ^ 2 *
        2 ^ phaseWordWidth (a + 8) L := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) hE
    _ = 2 ^ (128 * (a + 14) ^ 2 + phaseWordWidth (a + 8) L) := by
      rw [← pow_mul, ← pow_add]
      exact congrArg (fun n : ℕ => 2 ^ n) (by ring)
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold angularBitBudget; omega)

end DyadicEvaluation
