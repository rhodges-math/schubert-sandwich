import SchubertSandwich.Paper.ConditionalDecoder.EndpointCoefficientAddress
import Mathlib.Data.Nat.Bitwise

/-! # Finding the degree with indexed coefficient bits -/

namespace Sandwich

open PolynomialSystems

/-- The leading nonzero coefficient is found by decreasing the degree bound. -/
def endpointDegreeScan (polynomial : Polynomial ℤ) : ℕ → Option ℕ
  | 0 => if polynomial.coeff 0 = 0 then none else some 0
  | k + 1 => if polynomial.coeff (k + 1) = 0 then endpointDegreeScan polynomial k
      else some (k + 1)

/-- The first width magnitude positions determine whether a fitting integer is zero. -/
theorem signedMagnitude_nonzero_iff {value : ℤ} {width : ℕ} (fit : value.natAbs < 2 ^ width) :
    value ≠ 0 ↔ ∃ i < width, signedCoefficientBit value (i + 1) = true := by
  constructor
  · intro hn
    have habs : value.natAbs ≠ 0 := by simpa using hn
    by_contra h
    push Not at h
    have heq : value.natAbs = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < width
      · have hbit := h i hi
        cases hvalue : value.natAbs.testBit i
        · simp
        · exact (hbit hvalue).elim
      · have hz : value.natAbs < 2 ^ i :=
          fit.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hz]
    exact habs heq
  · rintro ⟨i, _, hbit⟩ rfl
    simp [signedCoefficientBit] at hbit

end Sandwich
