import SchubertSandwich.DyadicEvaluation.RadialJets

/-!
# Integer radial derivative tables

For a radius `p/t`, the radial values and first two derivatives share the integer denominator
`(p^2+t^2)^3`. Their integer numerators are polynomials of degree six in the input integers.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The quadratic denominator of a radial function at an integer quotient. -/
def radialBaseDenominator (p t : ℤ) : ℤ := p ^ 2 + t ^ 2

/-- The common denominator for radial values and their first two derivatives. -/
def radialCommonDenominator (p t : ℤ) : ℤ := radialBaseDenominator p t ^ 3

/-- The quadratic radial denominator is positive when the quotient denominator is nonzero. -/
theorem radialBaseDenominator_pos (p : ℤ) {t : ℤ} (ht : t ≠ 0) :
    0 < radialBaseDenominator p t :=
  add_pos_of_nonneg_of_pos (sq_nonneg p) (sq_pos_of_ne_zero ht)

/-- The common radial derivative denominator is positive for a defined integer quotient. -/
theorem radialCommonDenominator_pos (p : ℤ) {t : ℤ} (ht : t ≠ 0) :
    0 < radialCommonDenominator p t := pow_pos (radialBaseDenominator_pos p ht) 3

/-- The integer numerator table for the diagonal or off-diagonal radial second jet. -/
def radialNumeratorJet (isU : Bool) (p t : ℤ) : SecondJet Unit ℤ :=
  let D := radialBaseDenominator p t
  if isU then
    ⟨2 * p * t * D ^ 2, fun _ => 2 * (t ^ 2 - p ^ 2) * t ^ 2 * D,
      fun _ _ => 4 * p * (p ^ 2 - 3 * t ^ 2) * t ^ 3⟩
  else
    ⟨(t ^ 2 - p ^ 2) * D ^ 2, fun _ => -4 * p * t ^ 3 * D,
      fun _ _ => 4 * (3 * p ^ 2 - t ^ 2) * t ^ 4⟩

/-- Dividing the integer radial table by its common denominator gives the rational jet. -/
theorem radialNumeratorJet_div_denominator (isU : Bool) (p t : ℤ) (ht : t ≠ 0) :
    (radialNumeratorJet isU p t).map
      (fun v : ℤ => (v : ℚ) / (radialCommonDenominator p t : ℚ)) =
        if isU then radialUJet ((p : ℚ) / t) else radialAJet ((p : ℚ) / t) := by
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  have hD : (p : ℚ) ^ 2 + (t : ℚ) ^ 2 ≠ 0 := by
    exact_mod_cast (show p ^ 2 + t ^ 2 ≠ 0 from ne_of_gt (radialBaseDenominator_pos p ht))
  cases isU <;> ext i j
  all_goals
    simp only [radialNumeratorJet, radialCommonDenominator, radialBaseDenominator,
      SecondJet.map, radialAJet, radialUJet, radialA, radialU, radialADeriv, radialUDeriv,
      radialASecond, radialUSecond]
    push_cast
    field_simp
  all_goals ring

/-- The quadratic radial denominator is bounded by twice the square of an input bound. -/
theorem radialBaseDenominator_abs_le {p t B : ℤ} (hp : |p| ≤ B) (ht : |t| ≤ B) :
    |radialBaseDenominator p t| ≤ 2 * B ^ 2 := by
  have hp2 := pow_le_pow_left₀ (abs_nonneg p) hp 2
  have ht2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [radialBaseDenominator, abs_of_nonneg (add_nonneg (sq_nonneg p) (sq_nonneg t))]
  nlinarith [sq_abs p, sq_abs t]

/-- Radial numerator components are bounded by sixteen times the sixth power of an input bound. -/
theorem radialNumeratorJet_abs_le (isU : Bool) {p t B : ℤ} (hp : |p| ≤ B) (ht : |t| ≤ B) :
    |(radialNumeratorJet isU p t).value| ≤ 16 * B ^ 6 ∧
      (∀ i, |(radialNumeratorJet isU p t).first i| ≤ 16 * B ^ 6) ∧
      (∀ i j, |(radialNumeratorJet isU p t).second i j| ≤ 16 * B ^ 6) := by
  have hB : 0 ≤ B := (abs_nonneg p).trans hp
  have hp2 := pow_le_pow_left₀ (abs_nonneg p) hp 2
  have ht2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hD := radialBaseDenominator_abs_le hp ht
  have hdiff : |t ^ 2 - p ^ 2| ≤ 2 * B ^ 2 := by
    have h := abs_sub (t ^ 2) (p ^ 2)
    rw [abs_pow, abs_pow] at h
    nlinarith
  have hthreep : |3 * p ^ 2 - t ^ 2| ≤ 4 * B ^ 2 := by
    have h := abs_sub (3 * p ^ 2) (t ^ 2)
    norm_num only [abs_mul, abs_pow] at h
    nlinarith
  have hthreet : |p ^ 2 - 3 * t ^ 2| ≤ 4 * B ^ 2 := by
    have h := abs_sub (p ^ 2) (3 * t ^ 2)
    norm_num only [abs_mul, abs_pow] at h
    nlinarith
  cases isU
  · refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
    · change |(t ^ 2 - p ^ 2) * radialBaseDenominator p t ^ 2| ≤ _
      calc
        _ = |t ^ 2 - p ^ 2| * |radialBaseDenominator p t| ^ 2 := by rw [abs_mul, abs_pow]
        _ ≤ (2 * B ^ 2) * (2 * B ^ 2) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [pow_nonneg hB 6]
    · change |-4 * p * t ^ 3 * radialBaseDenominator p t| ≤ _
      calc
        _ = 4 * |p| * |t| ^ 3 * |radialBaseDenominator p t| := by norm_num [abs_mul, abs_pow]
        _ ≤ 4 * B * B ^ 3 * (2 * B ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [pow_nonneg hB 6]
    · change |4 * (3 * p ^ 2 - t ^ 2) * t ^ 4| ≤ _
      calc
        _ = 4 * |3 * p ^ 2 - t ^ 2| * |t| ^ 4 := by norm_num [abs_mul, abs_pow]
        _ ≤ 4 * (4 * B ^ 2) * B ^ 4 := by gcongr
        _ = _ := by ring
  · refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
    · change |2 * p * t * radialBaseDenominator p t ^ 2| ≤ _
      calc
        _ = 2 * |p| * |t| * |radialBaseDenominator p t| ^ 2 := by norm_num [abs_mul, abs_pow]
        _ ≤ 2 * B * B * (2 * B ^ 2) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [pow_nonneg hB 6]
    · change |2 * (t ^ 2 - p ^ 2) * t ^ 2 * radialBaseDenominator p t| ≤ _
      calc
        _ = 2 * |t ^ 2 - p ^ 2| * |t| ^ 2 * |radialBaseDenominator p t| := by
          norm_num [abs_mul, abs_pow]
        _ ≤ 2 * (2 * B ^ 2) * B ^ 2 * (2 * B ^ 2) := by gcongr
        _ ≤ _ := by nlinarith [pow_nonneg hB 6]
    · change |4 * p * (p ^ 2 - 3 * t ^ 2) * t ^ 3| ≤ _
      calc
        _ = 4 * |p| * |p ^ 2 - 3 * t ^ 2| * |t| ^ 3 := by norm_num [abs_mul, abs_pow]
        _ ≤ 4 * B * (4 * B ^ 2) * B ^ 3 := by gcongr
        _ = _ := by ring

/-- The degree-six radial polynomial budget fits the common quadratic binary budget. -/
theorem radial_binary_budget (L : ℕ) :
    16 * ((2 : ℤ) ^ L) ^ 6 ≤ (2 : ℤ) ^ (64 * (L + 1) ^ 2) := by
  have heq : 16 * ((2 : ℤ) ^ L) ^ 6 = (2 : ℤ) ^ (6 * L + 4) := by
    rw [show 6 * L + 4 = L * 6 + 4 by omega, pow_add, pow_mul]
    norm_num
    ring
  rw [heq]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.zero_le (L ^ 2)])

/-- All radial numerator jet components have a quadratic binary-length bound. -/
theorem radialNumeratorJet_abs_le_two_pow (isU : Bool) {p t : ℤ} {L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : |t| ≤ (2 : ℤ) ^ L) :
    |(radialNumeratorJet isU p t).value| ≤ (2 : ℤ) ^ (64 * (L + 1) ^ 2) ∧
      (∀ i, |(radialNumeratorJet isU p t).first i| ≤ (2 : ℤ) ^ (64 * (L + 1) ^ 2)) ∧
      (∀ i j, |(radialNumeratorJet isU p t).second i j| ≤ (2 : ℤ) ^ (64 * (L + 1) ^ 2)) := by
  have h := radialNumeratorJet_abs_le isU hp ht
  exact ⟨h.1.trans (radial_binary_budget L), fun i => (h.2.1 i).trans (radial_binary_budget L),
    fun i j => (h.2.2 i j).trans (radial_binary_budget L)⟩

/-- The common radial denominator has a quadratic binary-length bound. -/
theorem radialCommonDenominator_abs_le_two_pow {p t : ℤ} {L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : |t| ≤ (2 : ℤ) ^ L) :
    |radialCommonDenominator p t| ≤ (2 : ℤ) ^ (64 * (L + 1) ^ 2) := by
  have h := radialBaseDenominator_abs_le hp ht
  calc
    |radialCommonDenominator p t| = |radialBaseDenominator p t| ^ 3 := abs_pow _ _
    _ ≤ (2 * ((2 : ℤ) ^ L) ^ 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h 3
    _ ≤ 16 * ((2 : ℤ) ^ L) ^ 6 := by
      nlinarith [pow_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) L) 6]
    _ ≤ _ := radial_binary_budget L

end DyadicEvaluation
