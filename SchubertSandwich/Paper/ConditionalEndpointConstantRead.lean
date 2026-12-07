import SchubertSandwich.Paper.ConditionalEndpointConstantWires
import SchubertSandwich.Paper.ConditionalEndpointAddress

/-! # Reading any coefficient bit of a constant equation -/

namespace Sandwich

open MvPolynomial

/-- Apart from the coefficient of its own wire, a constant equation only has a constant term. -/
theorem EndpointSlabConstant.equation_coeff {d L : ℕ} {ν : Type*} [DecidableEq ν]
    (wire : EndpointSlabConstant d → ν) (b start : ℕ) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (c : EndpointSlabConstant d)
    (monomial : ν →₀ ℕ) :
    (c.equation wire b start table m).coeff monomial =
      if monomial = 0 then (c.numerator b start table m : ℤ)
      else if monomial = Finsupp.single (wire c) 1 then -(endpointDenominator b d L : ℤ)
      else 0 := by
  have hne : Finsupp.single (wire c) 1 ≠ (0 : ν →₀ ℕ) := by
    intro h
    have ht := congrArg (fun f : ν →₀ ℕ => f (wire c)) h
    simp at ht
  simp only [equation, coeff_sub, coeff_C, coeff_C_mul, coeff_X]
  by_cases h : monomial = 0
  · subst monomial
    simp [hne]
  · by_cases h' : monomial = Finsupp.single (wire c) 1
    · subst monomial
      simp [hne, Ne.symm hne]
    · simp [h, h', Ne.symm h, Ne.symm h']

/-- A numerator bit is immediate or asks exactly one one-based prefix address. -/
def EndpointSlabConstant.bitPlan {d L : ℕ} (b start : ℕ)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (position : ℕ) :
    EndpointSlabConstant d → Bool ⊕ ℕ
  | .midpoint i =>
      (endpointMidpointAddress (b * targetRadiusExponent d L) (b * targetCoordinateNumber i)
        L start position).elim (.inl false) .inr
  | .halfLength i =>
      let first := endpointHalfLengthPosition b d L (targetCoordinateNumber i) start
      .inl (decide (first = position) || decide (first + 1 = position))
  | .lower i =>
      .inl (if (m i).val < targetRadiusExponent d L then
        decide (b * (targetRadiusExponent d L - ((m i).val + 1)) = position) else false)
  | .upper i => .inl (decide (b * (targetRadiusExponent d L - (m i).val) = position))
  | .tolerance => .inl (decide (position = 0))

/-- The prefix membership answer supplies exactly the indicated bit of the numerator. -/
theorem EndpointSlabConstant.bitPlan_correct {d L b : ℕ} (hb : 0 < b) (start : ℕ)
    (table : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (position : ℕ)
    (c : EndpointSlabConstant d) : (by
    classical
    exact (c.numerator b start table m).testBit position =
      (c.bitPlan b start m position).elim id
        (fun r => decide (r ∈ endpointPrefixOracle start table))) := by
  classical
  cases c with
  | midpoint i =>
      simp only [numerator, bitPlan, endpointMidpointAddress_eq, endpointMidpoint_readOracle hb]
      cases endpointMidpointQuery (L := L) b i start position <;> rfl
  | halfLength i => exact endpointHalfLengthNumerator_read b d L _ start position
  | lower i =>
      by_cases hm : (m i).val < targetRadiusExponent d L
      · simpa only [numerator, bitPlan, endpointBinLowerNumerator, ite_eq_left hm, Sum.elim_inl,
          id_eq] using endpointPowerNumerator_read b d L ((m i).val + 1) position
      · simp only [numerator, bitPlan, endpointBinLowerNumerator, ite_eq_right hm, Nat.zero_testBit,
          Sum.elim_inl, id_eq]
  | upper i => exact endpointPowerNumerator_read b d L (m i).val position
  | tolerance =>
      change (1 : ℕ).testBit position = decide (position = 0)
      have h : (2 ^ 0 : ℕ).testBit position = decide (0 = position) := Nat.testBit_two_pow
      simpa only [pow_zero, eq_comm] using h

end Sandwich
