import SchubertSandwich.Paper.ConditionalEndpointCoefficients

/-! # Linear equations for the constants of the endpoint formula -/

namespace Sandwich

open MvPolynomial

/-- The scalar constants in the projection formula, each with denominator `1 / τ`. -/
inductive EndpointSlabConstant (d : ℕ)
  | midpoint (i : Fin d)
  | halfLength (i : Fin d)
  | lower (i : Fin d)
  | upper (i : Fin d)
  | tolerance

/-- With the common denominator, only midpoint coefficients depend on the table. -/
def EndpointSlabConstant.numerator {d L : ℕ} (b start : ℕ) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) : EndpointSlabConstant d → ℕ
  | .midpoint i => endpointMidpointNumerator b i start table
  | .halfLength i => endpointHalfLengthNumerator b d L (targetCoordinateNumber i) start
  | .lower i => endpointBinLowerNumerator b d L (m i)
  | .upper i => endpointPowerNumerator b d L (m i).val
  | .tolerance => 1

/-- The values given to the arithmetic and sign conditions. -/
def EndpointSlabConstant.value {d : ℕ} (box : TargetSlab d) (τ : ℝ) :
    EndpointSlabConstant d → ℝ
  | .midpoint i => box.center i
  | .halfLength i => box.halfWidth i
  | .lower i => box.lower i
  | .upper i => box.upper i
  | .tolerance => τ

/-- The cleared integer coefficient times `τ` recovers the corresponding constant. -/
theorem EndpointSlabConstant.numerator_value {d L b start : ℕ} (hs : start ≤ L)
    (table : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot : Fin d)
    (c : EndpointSlabConstant d) :
    (c.numerator b start table m : ℝ) * encodedTargetRadius b d L =
      c.value (targetPrefixSlab b start table m pivot) (encodedTargetRadius b d L) := by
  cases c with
  | midpoint i =>
      change (endpointMidpointNumerator b i start table : ℝ) * encodedTargetRadius b d L = _
      have hτ : 0 < encodedTargetRadius b d L := pow_pos (targetRadix_pos _) _
      rw [endpointMidpointNumerator_value, div_mul_cancel₀ _ hτ.ne']
      rfl
  | halfLength i =>
      apply endpointHalfLengthNumerator_value
      apply (Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) hs).trans
      unfold targetRadiusExponent
      nlinarith
  | lower i =>
      change ((if (m i).val < targetRadiusExponent d L
          then endpointPowerNumerator b d L ((m i).val + 1) else 0 : ℕ) : ℝ) *
        encodedTargetRadius b d L = _
      by_cases hm : (m i).val < targetRadiusExponent d L
      · simpa only [EndpointSlabConstant.value, targetPrefixSlab, ite_eq_left hm] using
          (endpointPowerNumerator_value (b := b) (Nat.succ_le_of_lt hm))
      · simp only [EndpointSlabConstant.value, targetPrefixSlab, ite_eq_right hm, Nat.cast_zero,
          zero_mul]
  | upper i => exact endpointPowerNumerator_value (Nat.le_of_lt_succ (m i).isLt)
  | tolerance => simp only [numerator, value, Nat.cast_one, one_mul]

/-- Adjoin one variable `wire c` for each constant `c` and impose `(1 / τ) z_c = c / τ`.
Write the nonnegative numerator first so its sign bit is independent of the prefix. -/
noncomputable def EndpointSlabConstant.equation {d L : ℕ} {ν : Type*}
    (wire : EndpointSlabConstant d → ν)
    (b start : ℕ) (table : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (c : EndpointSlabConstant d) : MvPolynomial ν ℤ :=
  C (c.numerator b start table m : ℤ) - C (endpointDenominator b d L : ℤ) * X (wire c)

/-- These additional conditions are linear, so they preserve the degree-two bound. -/
theorem EndpointSlabConstant.equation_degree {d L : ℕ} {ν : Type*}
    (wire : EndpointSlabConstant d → ν) (b start : ℕ) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (c : EndpointSlabConstant d) :
    (equation wire b start table m c).totalDegree ≤ 1 := by
  unfold equation
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; decide) ?_)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

/-- The linear equations uniquely force the correct constant on every new wire. -/
theorem EndpointSlabConstant.equation_iff {d L b start : ℕ} {ν : Type*}
    (wire : EndpointSlabConstant d → ν) (hs : start ≤ L) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot : Fin d)
    (z : ν → ℝ) (c : EndpointSlabConstant d) :
    eval₂ (Int.castRingHom ℝ) z (equation wire b start table m c) = 0 ↔
      z (wire c) = c.value (targetPrefixSlab b start table m pivot)
        (encodedTargetRadius b d L) := by
  have hτ : 0 < encodedTargetRadius b d L := pow_pos (targetRadix_pos _) _
  simp only [equation, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, Int.coe_castRingHom,
    Int.cast_natCast, sub_eq_zero, endpointDenominator_value]
  rw [eq_comm, ← c.numerator_value hs table m pivot, ← div_eq_inv_mul,
    div_eq_iff hτ.ne', mul_comm]

end Sandwich
