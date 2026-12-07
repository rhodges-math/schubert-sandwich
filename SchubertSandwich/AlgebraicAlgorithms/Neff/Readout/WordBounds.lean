import SchubertSandwich.AlgebraicAlgorithms.Neff.Readout.Construction.Rounding
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.PairResidual

/-! # Integer widths for pairing and final coordinate rounding -/

namespace PolynomialSystems.GaussianFraction

open RelativizedClasses

/-- Clearing both denominators adds the two width bounds and a sum bit. -/
theorem pairCoordinateFraction_fits {x y : GaussianFraction} {b c : ℕ}
    (hx : x.Fits b) (hy : y.Fits c) :
    (pairCoordinateFraction x.real y.real x.denominator y.denominator x.denominator_pos
      y.denominator_pos).Fits
      (b + c + 1) := by
  have hxRe : x.real.natAbs ≤ 2 ^ b := (Nat.le_add_right _ _).trans hx.1
  have hyRe : y.real.natAbs ≤ 2 ^ c := (Nat.le_add_right _ _).trans hy.1
  have ha : x.real.natAbs * y.denominator ≤ 2 ^ (b + c) := by
    rw [pow_add]
    exact Nat.mul_le_mul hxRe hy.2
  have hb : y.real.natAbs * x.denominator ≤ 2 ^ (b + c) := by
    rw [Nat.add_comm b c, pow_add]
    exact Nat.mul_le_mul hyRe hx.2
  constructor
  · change (x.real * (y.denominator : ℤ)).natAbs + (y.real * (x.denominator : ℤ)).natAbs ≤ _
    simp only [Int.natAbs_mul, Int.natAbs_natCast, pow_succ, Nat.mul_two]
    exact Nat.add_le_add ha hb
  · change x.denominator * y.denominator ≤ _
    rw [pow_succ, pow_add]
    exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_mul_of_pos_right _ (by decide))

/-- Each selected real or imaginary numerator obeys the bound on the Gaussian fraction record. -/
theorem rootFractionNumerator_natAbs_le {b : ℕ} {x : GaussianFraction} (hx : x.Fits b)
    (imag : Bool) :
    (rootFractionNumerator x imag).natAbs ≤ 2 ^ b := by
  cases imag
  · exact (Nat.le_add_right _ _).trans hx.1
  · exact (Nat.le_add_left _ _).trans hx.1

/-- Floor onto the lower dyadic grid remains in the signed word. -/
theorem dyadicNumerators_signedFit {q width precision b : ℕ} {x : GaussianFraction}
    (hx : x.Fits b) (hb : b + (precision + 2) ≤ width) (hWidth : width + 1 < 2 ^ q)
    (imag : Bool) :
    signedWordFits (2 ^ q) (x.value.dyadicNumerators precision |>.coordinate imag) := by
  let a := rootFractionNumerator x imag
  let value := (2 : ℚ) ^ (precision + 2) * ((a : ℚ) / x.denominator)
  have ha : |(a : ℚ)| ≤ (2 : ℚ) ^ b := by
    have h := rootFractionNumerator_natAbs_le hx imag
    have hi : |a| ≤ (2 : ℤ) ^ b := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    exact_mod_cast hi
  have hden : 1 ≤ (x.denominator : ℚ) := by exact_mod_cast Nat.one_le_of_lt x.denominator_pos
  have hden₀ : 0 ≤ (x.denominator : ℚ) := Nat.cast_nonneg _
  have hz : |value| ≤ (2 : ℚ) ^ width := by
    change |(2 : ℚ) ^ (precision + 2) * ((a : ℚ) / x.denominator)| ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by decide : (0 : ℚ) ≤ 2) _),
      abs_div, abs_of_nonneg hden₀, ← mul_div_assoc]
    apply (div_le_self (by positivity) hden).trans
    calc
      _ ≤ (2 : ℚ) ^ (precision + 2) * 2 ^ b := mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by omega)
  let bound : ℤ := 2 ^ width
  have hbound : (bound : ℚ) = (2 : ℚ) ^ width := by simp only [bound, Int.cast_pow, Int.cast_ofNat]
  have hLo : -bound ≤ ⌊value⌋ := by
    have h : ((-bound : ℤ) : ℚ) ≤ value := by rw [Int.cast_neg, hbound]; exact (abs_le.mp hz).1
    simpa only [Int.floor_intCast] using Int.floor_le_floor h
  have hHi : ⌊value⌋ ≤ bound := by
    have h : value ≤ (bound : ℚ) := by rw [hbound]; exact (abs_le.mp hz).2
    simpa only [Int.floor_intCast] using Int.floor_le_floor h
  have he : (x.value.dyadicNumerators precision).coordinate imag = ⌊value⌋ := by
    cases imag <;> rfl
  rw [he]
  exact signedWordFits_of_abs_le hWidth (abs_le.mpr ⟨hLo, hHi⟩)

end PolynomialSystems.GaussianFraction
