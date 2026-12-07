import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandBits
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorWidth
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.FixedScaleDivision
import SchubertSandwich.AlgebraicAlgorithms.Algebra.TaylorNumeratorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.PolyKit

/-! # Candidate bank, bounds (part C, the bit budget)

The budget `candBits` is polynomial in `d, r, c, w`, and below `2 ^ q` it leaves room for every
word and for the floor width `2 ^ (q / 2 - 2)`. -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

/-- The common candidate bit bound covers the degree, radius and clearance exponents. -/
theorem candBits_ge (d r c w : ℕ) : d + r + c + 4 ≤ candBits d r c w := by
  unfold candBits
  omega

/-- The candidate bit bound is polynomial in the sum of its parameters and input width. -/
theorem candBits_poly : ∃ C k : ℕ, ∀ d r c w, candBits d r c w ≤ C * (d + r + c + w + 2) ^ k := by
  refine ⟨1, 200, fun d r c w => ?_⟩
  rw [one_mul]
  generalize hN : d + r + c + w + 2 = N
  have hN2 : 2 ≤ N := by omega
  have bd : d ≤ N ^ 1 := by rw [pow_one]; omega
  have br : r ≤ N ^ 1 := by rw [pow_one]; omega
  have bc : c ≤ N ^ 1 := by rw [pow_one]; omega
  have bw : w ≤ N ^ 1 := by rw [pow_one]; omega
  have bU1 : candU1 d r c w ≤ N ^ 10 := by unfold candU1; pb_close
  have bU2 : candU2 d r c w ≤ N ^ 10 := by unfold candU2; pb_close
  have bD : candDbits d r c w ≤ N ^ 30 := by unfold candDbits; pb_close
  have bNb : candNbits d r c w ≤ N ^ 40 := by unfold candNbits; pb_close
  have bNB : candNB d r c w ≤ N ^ 60 := by unfold candNB; pb_close
  unfold candBits
  pb_close

/-- The candidate bit bound ensures the degree, determinant and evaluation words fit their banks. -/
theorem candBits_basic {d r c w q : ℕ} (h : candBits d r c w < 2 ^ q) :
    7 ≤ q ∧ d < taylorBankHalf q ∧ 2 * d + 2 ≤ 2 ^ q ∧ candDbits d r c w + 1 < 2 ^ q ∧
      2 * candU2 d r c w + 1 < 2 ^ q := by
  have hU2 : 3 * d ≤ candU2 d r c w := by unfold candU2; omega
  have hsq : 1 ≤ (candNB d r c w + c + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold candBits at h
  have hq : 7 ≤ q := by
    by_contra hq
    have : 2 ^ q ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hhalf : 2 ^ q = 2 * 2 ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨hq, ?_, by omega, by omega, by omega⟩
  show d < 2 ^ (q - 1)
  omega

/-- The candidate bit bound leaves room for fixed-scale division and its workspace. -/
theorem candFloorWidth_spec {d r c w q : ℕ} (h : candBits d r c w < 2 ^ q) :
    candNB d r c w + c ≤ candFloorWidth q ∧
      fixedScaleDivisionCapacity (candFloorWidth q + 1) (candFloorWidth q) < 2 ^ q := by
  have hq := (candBits_basic h).1
  have hsplit : q = 2 * (q / 2 - 2) + 4 + q % 2 := by omega
  have e : 2 ^ q = 16 * (2 ^ (q / 2 - 2)) ^ 2 ∨ 2 ^ q = 32 * (2 ^ (q / 2 - 2)) ^ 2 := by
    rcases Nat.mod_two_eq_zero_or_one q with hm | hm
    · left
      conv_lhs => rw [hsplit]
      rw [hm]
      ring
    · right
      conv_lhs => rw [hsplit]
      rw [hm]
      ring
  unfold candFloorWidth fixedScaleDivisionCapacity
  generalize 2 ^ (q / 2 - 2) = W at e
  unfold candBits at h
  generalize hX : candNB d r c w + c + 1 = X at h
  constructor
  · by_contra hc
    have hWX : W ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · have hW1 : 1 ≤ W := by
      rcases Nat.eq_zero_or_pos W with h0 | h0
      · subst h0
        have : 0 < 2 ^ q := Nat.two_pow_pos q
        omega
      · exact h0
    have hWW : W ≤ W ^ 2 := by nlinarith
    have hsq : (W + 1) * (W + 1) = W ^ 2 + 2 * W + 1 := by ring
    omega

end RelativizedClasses
