import SchubertSandwich.Paper.DyadicEvaluationProgram
import SchubertSandwich.CompactIncidence.CoordinateNorms

/-! # Full Euclidean jet error budgets

The one polynomial guard absorbs the cardinalities of every value, Jacobian
and Hessian table, including the two real components of both complex matrices.
-/

namespace Sandwich

open CompactIncidence

/-- Every real value, first or second output table has the same exponential card budget. -/
theorem dyadic_real_tensor_card_bound (n k : ℕ) (hk : k ≤ 3) :
    coordinateDimension n ^ k ≤ 2 ^ (3 * coordinateDimension n + 2 * n + 4) := by
  have hd : coordinateDimension n ≤ 2 ^ coordinateDimension n := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ (2 ^ coordinateDimension n) ^ k := Nat.pow_le_pow_left hd k
    _ = 2 ^ (coordinateDimension n * k) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
      have hmul := Nat.mul_le_mul_left (coordinateDimension n) hk
      omega)

/-- The corresponding realified two-matrix tables have the same card budget. -/
theorem dyadic_matrix_tensor_card_bound (n k : ℕ) (hk : k ≤ 2) :
    4 * n * n * coordinateDimension n ^ k ≤
      2 ^ (3 * coordinateDimension n + 2 * n + 4) := by
  have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hd : coordinateDimension n ≤ 2 ^ coordinateDimension n := Nat.le_of_lt Nat.lt_two_pow_self
  have hdpow : coordinateDimension n ^ k ≤ 2 ^ (coordinateDimension n * k) := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hd k
  calc
    _ ≤ 4 * 2 ^ n * 2 ^ n * 2 ^ (coordinateDimension n * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hn) hdpow
    _ = 2 ^ (2 + n + n + coordinateDimension n * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
      have hmul := Nat.mul_le_mul_left (coordinateDimension n) hk
      omega)

private theorem tensor_factor_le_guard (n card : ℕ)
    (hcard : card ≤ 2 ^ (3 * coordinateDimension n + 2 * n + 4)) :
    (card + 1) * (4 * n + 2) ≤ 2 ^ (4 * coordinateDimension n + 4 * n + 16) := by
  have hone : 1 ≤ 2 ^ (3 * coordinateDimension n + 2 * n + 4) :=
    one_le_pow₀ (by decide)
  have hc : card + 1 ≤ 2 ^ (3 * coordinateDimension n + 2 * n + 4 + 1) := by
    rw [pow_succ]
    omega
  have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hp : 1 ≤ 2 ^ n := one_le_pow₀ (by decide)
  have ha : 4 * n + 2 ≤ 2 ^ (n + 3) := by
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    omega
  calc
    _ ≤ 2 ^ (3 * coordinateDimension n + 2 * n + 4 + 1) * 2 ^ (n + 3) :=
      Nat.mul_le_mul hc ha
    _ = 2 ^ ((3 * coordinateDimension n + 2 * n + 4 + 1) + (n + 3)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Uniform scalar output errors give the full Euclidean table error at requested precision. -/
theorem dyadic_full_tensor_error {ι : Type*} [Fintype ι] (n accuracy : ℕ) (error : ι → ℝ)
    (hcard : Fintype.card ι ≤ 2 ^ (3 * coordinateDimension n + 2 * n + 4))
    (herror : ∀ i, |error i| ≤ (4 * (n : ℝ) + 2) *
      ((2 : ℝ) ^ dyadicJetPrecision n accuracy)⁻¹) :
    ‖WithLp.toLp 2 error‖ ≤ ((2 : ℝ) ^ accuracy)⁻¹ := by
  have hroot : Real.sqrt (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hc0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith [sq_nonneg (Fintype.card ι : ℝ)]
  have hfactor : ((Fintype.card ι : ℝ) + 1) * (4 * (n : ℝ) + 2) ≤
      (2 : ℝ) ^ (4 * coordinateDimension n + 4 * n + 16) := by
    exact_mod_cast tensor_factor_le_guard n (Fintype.card ι) hcard
  calc
    _ ≤ Real.sqrt (Fintype.card ι) *
        ((4 * (n : ℝ) + 2) * ((2 : ℝ) ^ dyadicJetPrecision n accuracy)⁻¹) :=
      norm_toLp_two_le_of_entries error _ (by positivity) herror
    _ ≤ ((Fintype.card ι : ℝ) + 1) *
        ((4 * (n : ℝ) + 2) * ((2 : ℝ) ^ dyadicJetPrecision n accuracy)⁻¹) := by
      gcongr
    _ = (((Fintype.card ι : ℝ) + 1) * (4 * (n : ℝ) + 2)) *
        ((2 : ℝ) ^ dyadicJetPrecision n accuracy)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ (2 : ℝ) ^ (4 * coordinateDimension n + 4 * n + 16) *
        ((2 : ℝ) ^ dyadicJetPrecision n accuracy)⁻¹ := by gcongr
    _ = _ := by
      rw [dyadicJetPrecision, show accuracy + 4 * coordinateDimension n + 4 * n + 16 =
        accuracy + (4 * coordinateDimension n + 4 * n + 16) by omega]
      conv_lhs => rhs; rw [pow_add]
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The same computed guard controls the scalar marker value error. -/
theorem dyadic_scalar_error (n accuracy : ℕ) (error : ℝ)
    (herror : |error| ≤ (4 * (n : ℝ) + 2) *
      ((2 : ℝ) ^ dyadicJetPrecision n accuracy)⁻¹) :
    |error| ≤ ((2 : ℝ) ^ accuracy)⁻¹ := by
  have h := dyadic_full_tensor_error n accuracy (fun _ : Fin 1 => error)
    (by simpa only [Fintype.card_fin] using
      (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) : 1 ≤ 2 ^ (3 * coordinateDimension n + 2 * n + 4)))
    (fun _ => herror)
  simpa only [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs] using h

end Sandwich
