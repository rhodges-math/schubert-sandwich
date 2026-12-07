import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.DivisionBounds

/-! # Signed word bounds for the two correction comparisons -/

namespace PolynomialSystems

/-- The integer obtained by the signed shift before the correction tests. -/
def geometricQuotientGuess (a b : ℤ) (scale terms : ℕ) : ℤ :=
  geometricQuotientNumerator a b scale terms >>> (scale * terms)

/-- Dividing the numerator by the dyadic scale removes that scale from its bit bound. -/
theorem geometricQuotientGuess_abs_le (a b : ℤ) (scale terms width : ℕ)
    (hb : 0 ≤ b) (hcap : (b : ℝ) ≤ (2 : ℝ) ^ scale)
    (ha : |(a : ℝ)| ≤ (2 : ℝ) ^ width) :
    |geometricQuotientGuess a b scale terms| ≤ (2 : ℤ) ^ (width + terms) := by
  let N := geometricQuotientNumerator a b scale terms
  let D := (2 : ℤ) ^ (scale * terms)
  let B := (2 : ℤ) ^ (width + terms)
  have hD : 0 < D := by dsimp [D]; positivity
  have h : |N| ≤ B * D := by
    dsimp [B, D, N]
    rw [← pow_add]
    exact_mod_cast geometricQuotientNumerator_abs_le a b scale terms width hb hcap ha
  change |(N >>> (scale * terms))| ≤ B
  rw [Int.shiftRight_eq_div_pow, Int.natCast_pow]
  change |N / D| ≤ B
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  refine abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hD).mpr ?_, Int.ediv_le_of_le_mul hD hhi⟩
  rwa [neg_mul]

/-- Subtraction before either comparison fits with two extra magnitude bits. -/
theorem geometricCorrectionDifference_abs_le (a b : ℤ) (scale terms width : ℕ)
    (hterms : 0 < terms) (hb : 0 ≤ b) (hcap : (b : ℝ) ≤ (2 : ℝ) ^ scale)
    (ha : |(a : ℝ)| ≤ (2 : ℝ) ^ width) {offset : ℤ} (hoffset : |offset| ≤ 1) :
    |a - (geometricQuotientGuess a b scale terms + offset) * b| ≤
      (2 : ℤ) ^ (width + terms + scale * terms + 2) := by
  let G := geometricQuotientGuess a b scale terms
  let B := (2 : ℤ) ^ (width + terms)
  let D := (2 : ℤ) ^ scale
  have hG : |G| ≤ B := geometricQuotientGuess_abs_le a b scale terms width hb hcap ha
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by decide)
  have hD : 1 ≤ D := by dsimp [D]; exact one_le_pow₀ (by decide)
  have hA : |a| ≤ B := by
    have h : |a| ≤ (2 : ℤ) ^ width := by exact_mod_cast ha
    exact h.trans (pow_le_pow_right₀ (by decide) (by omega))
  have hbr : b ≤ D := by dsimp [D]; exact_mod_cast hcap
  have hshift : |G + offset| ≤ 2 * B := by
    have h:= (abs_add_le G offset).trans (add_le_add hG hoffset)
    linarith
  have habs : |(G + offset) * b| ≤ 2 * B * D := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_mul hshift hbr hb (by positivity)
  have hBD : B ≤ B * D := le_mul_of_one_le_right (zero_le_one.trans hB) hD
  calc
    _ ≤ |a| + |(G + offset) * b| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 ((G + offset) * b)
    _ ≤ B + 2 * B * D := add_le_add hA habs
    _ ≤ 4 * (B * D) := by linarith
    _ = (2 : ℤ) ^ (width + terms + scale + 2) := by
      dsimp [B, D]
      rw [pow_add, pow_add]
      ring
    _ ≤ _ := pow_le_pow_right₀ (by decide) (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hterms) _) _)

end PolynomialSystems
