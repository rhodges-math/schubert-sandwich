import SchubertSandwich.Paper.ConditionalEndpointSpecification
import SchubertSandwich.Paper.ConditionalTargetPrefixBits
import SchubertSandwich.Paper.TargetPrefix.NormalBins

/-! # Integer coefficients in the endpoint formula -/

namespace Sandwich

/-- The coefficient of the constant wire in `(1 / τ) z_c = c / τ`. -/
def endpointDenominator (b d L : ℕ) : ℕ := 2 ^ (b * targetRadiusExponent d L)

/-- The cleared denominator is exactly the inverse of the slab tolerance. -/
theorem endpointDenominator_value (b d L : ℕ) :
    (endpointDenominator b d L : ℝ) = (encodedTargetRadius b d L)⁻¹ := by
  simp only [endpointDenominator, encodedTargetRadius, targetRadix, Nat.cast_pow,
    Nat.cast_ofNat, inv_pow, ← pow_mul, inv_inv]

/-- The denominator has a single bit at its radius exponent. -/
theorem endpointDenominator_read (b d L position : ℕ) :
    (endpointDenominator b d L).testBit position =
      decide (b * targetRadiusExponent d L = position) :=
  Nat.testBit_two_pow

/-- The clearance of `2 ^ (-b * h)` by the common denominator. -/
def endpointPowerNumerator (b d L h : ℕ) : ℕ := 2 ^ (b * (targetRadiusExponent d L - h))

/-- A bin endpoint is an integral multiple of the common tolerance. -/
theorem endpointPowerNumerator_value {b d L h : ℕ} (hh : h ≤ targetRadiusExponent d L) :
    (endpointPowerNumerator b d L h : ℝ) * encodedTargetRadius b d L = targetRadix b ^ h := by
  have hsum : b * (targetRadiusExponent d L - h) + b * h = b * targetRadiusExponent d L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hh]
  rw [endpointPowerNumerator, Nat.cast_pow, Nat.cast_ofNat, encodedTargetRadius, targetRadix,
    inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← hsum, pow_add]
  field_simp

/-- Only the position given by the two binary exponents can be nonzero at a bin endpoint. -/
theorem endpointPowerNumerator_read (b d L h position : ℕ) :
    (endpointPowerNumerator b d L h).testBit position =
      decide (b * (targetRadiusExponent d L - h) = position) :=
  Nat.testBit_two_pow

/-- The lower bin endpoint vanishes in the last bin. -/
def endpointBinLowerNumerator (b d L : ℕ) (m : Fin (targetRadiusExponent d L + 1)) : ℕ :=
  if m.val < targetRadiusExponent d L then endpointPowerNumerator b d L (m.val + 1) else 0

/-- The index of the lower of the two one bits of the cleared half-length. -/
def endpointHalfLengthPosition (b d L coordinate start : ℕ) : ℕ :=
  b * (targetRadiusExponent d L - coordinate * start)

/-- The cleared half-length has ones in two consecutive positions. -/
def endpointHalfLengthNumerator (b d L coordinate start : ℕ) : ℕ :=
  2 ^ endpointHalfLengthPosition b d L coordinate start +
    2 ^ (endpointHalfLengthPosition b d L coordinate start + 1)

/-- The constant wire represents the half-length of the prefix interval. -/
theorem endpointHalfLengthNumerator_value {b d L coordinate start : ℕ}
    (h : coordinate * start ≤ targetRadiusExponent d L) :
    (endpointHalfLengthNumerator b d L coordinate start : ℝ) * encodedTargetRadius b d L =
      3 * targetRadix b ^ (coordinate * start) := by
  have heq : endpointHalfLengthNumerator b d L coordinate start =
      3 * endpointPowerNumerator b d L (coordinate * start) := by
    unfold endpointHalfLengthNumerator endpointHalfLengthPosition endpointPowerNumerator
    rw [pow_succ]
    omega
  rw [heq, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, endpointPowerNumerator_value h]

/-- Static half-length coefficient queries use no oracle. -/
theorem endpointHalfLengthNumerator_read (b d L coordinate start position : ℕ) :
    let k := endpointHalfLengthPosition b d L coordinate start
    (endpointHalfLengthNumerator b d L coordinate start).testBit position =
      (decide (k = position) || decide (k + 1 = position)) := by
  intro k
  change (2 ^ k + 2 ^ (k + 1) : ℕ).testBit position = _
  have hlt : (2 : ℕ) ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hadd : (2 : ℕ) ^ k + 2 ^ (k + 1) = 2 ^ k ||| 2 ^ (k + 1) := by
    simpa only [Nat.mul_one, Nat.add_comm, Nat.or_comm] using Nat.two_pow_add_eq_or_of_lt hlt 1
  rw [hadd, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]

/-- For a successful midpoint test, one membership query supplies the coefficient bit. -/
theorem endpointMidpoint_readOracle {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (start position : ℕ) (a : Fin L → Bool) :
    (endpointMidpointNumerator b i start a).testBit position =
      (endpointMidpointQuery (L := L) b i start position).elim false
        (fun r => by classical exact decide (r.val + 1 ∈ endpointPrefixOracle start a)) := by
  classical
  rw [endpointMidpointNumerator_read hb]
  cases h : endpointMidpointQuery b i start position with
  | none => rfl
  | some r =>
      change a r = decide (r.val + 1 ∈ endpointPrefixOracle start a)
      have hstart := ((endpointMidpointQuery_eq hb i start position r).mp h).1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      constructor
      · intro ha
        exact ⟨r, rfl, hstart, ha⟩
      · rintro ⟨s, heq, _, ha⟩
        have hrs : r = s := Fin.ext (Nat.add_right_cancel heq)
        exact hrs ▸ ha

end Sandwich
