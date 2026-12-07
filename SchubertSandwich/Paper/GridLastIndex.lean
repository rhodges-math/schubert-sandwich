import SchubertSandwich.Paper.GridRoundingFP

/-! # Last bounded grid indices

A negative upper grid coordinate has no nonnegative index, represented by minus one.
Otherwise a floor quotient, capped by the last grid index, gives the closed interval endpoint.
-/

namespace Sandwich

open Complexity LinearProgramming

/-- The last allowed grid index, with minus one denoting an empty nonnegative interval. -/
def gridLastQuotient (numerator denominator cap : ℤ) : ℤ :=
  if numerator < 0 then -1 else min cap (numerator.tdiv denominator)

/-- A nonnegative grid index precedes the last index exactly when both upper bounds hold. -/
theorem le_gridLastQuotient_iff (numerator denominator cap : ℤ) (hden : 0 < denominator)
    (index : ℤ) (hindex : 0 ≤ index) :
    index ≤ gridLastQuotient numerator denominator cap ↔
      index ≤ cap ∧ index * denominator ≤ numerator := by
  by_cases hneg : numerator < 0
  · rw [gridLastQuotient, ite_eq_left hneg]
    have hnonnegative := mul_nonneg hindex hden.le
    omega
  · rw [gridLastQuotient, ite_eq_right hneg, le_min_iff,
      Int.tdiv_eq_ediv_of_nonneg (le_of_not_gt hneg), Int.le_ediv_iff_mul_le hden]

/-- Truncating integer division never increases the numerator's absolute value. -/
theorem abs_tdiv_le_abs (numerator denominator : ℤ) :
    |numerator.tdiv denominator| ≤ |numerator| := by
  have h : (Int.natAbs (numerator.tdiv denominator) : ℤ) ≤ (numerator.natAbs : ℤ) := by
    exact_mod_cast (show Int.natAbs (numerator.tdiv denominator) ≤ numerator.natAbs from by
      rw [Int.natAbs_tdiv]
      exact Nat.div_le_self _ _)
  simpa only [Int.natCast_natAbs] using h

/-- The last clipped index has a magnitude bound independent of the denominator. -/
theorem abs_gridLastQuotient_le {numerator denominator cap : ℤ} {u v : ℕ}
    (hnum : |numerator| ≤ (2 : ℤ) ^ u) (hcap : |cap| ≤ (2 : ℤ) ^ v) :
    |gridLastQuotient numerator denominator cap| ≤ (2 : ℤ) ^ (u + v + 2) := by
  unfold gridLastQuotient
  split_ifs
  · norm_num only [abs_neg, abs_one]
    exact one_le_pow₀ (by norm_num)
  · rcases le_total cap (numerator.tdiv denominator) with h | h
    · rw [min_eq_left h]
      exact hcap.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · rw [min_eq_right h]
      exact ((abs_tdiv_le_abs numerator denominator).trans hnum).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Clipped floor endpoints are computed with one signed quotient and two comparisons. -/
theorem gridLastQuotient_wordFn {W : List Bool → ℕ} {a b cap : List Bool → ℤ}
    (ha : WordFn W a) (hb : WordFn W b) (hcap : WordFn W cap)
    (hfit : ∀ z, Fits (W z) (a z)) (hden : ∀ z, Fits (W z) (b z))
    (hwidth : ∀ z, 2 ≤ W z)
    (hdifference : ∀ z, Fits (W z) ((a z).tdiv (b z) - cap z)) :
    WordFn W fun z => gridLastQuotient (a z) (b z) (cap z) := by
  have hquotient := ha.tdiv_total hb hfit hden hwidth
  have hminimum : WordFn W (fun z => min (cap z) ((a z).tdiv (b z))) := by
    apply (WordFn.ite (FPPred.le_of_wordFn hquotient hcap hdifference) hquotient hcap).of_eq
    intro z
    split_ifs with h
    · exact (min_eq_right h).symm
    · exact (min_eq_left (le_of_not_ge h)).symm
  exact WordFn.ite (FPPred.neg_of_wordFn ha hfit) (WordFn.const ha.width (-1)) hminimum

end Sandwich
