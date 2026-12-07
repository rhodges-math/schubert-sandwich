import SchubertSandwich.Paper.EvaluationMargins
import SchubertSandwich.CompactIncidence.CoordinateNorms
import SchubertSandwich.CompactIncidence.EuclideanTensorBounds
import Mathlib.Tactic.IntervalCases

/-! # The precision for the affine value and Jacobian

The least dyadic precision absorbs the square-root dimension factor in the
maximum-norm comparison. Internal guard bits cover the entrywise assembly.
-/

namespace Sandwich

open CompactIncidence

private theorem clog_four_iff (d a : ℕ) :
    Nat.clog 4 d ≤ a ↔ Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ a := by
  rw [Nat.clog_le_iff_le_pow (by decide), Real.sqrt_le_iff]
  have hp : (((4 : ℕ) ^ a : ℕ) : ℝ) = ((2 : ℝ) ^ a) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm a 2, pow_mul]
    norm_num
  simp only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2), true_and, ← hp]
  exact_mod_cast (Iff.rfl : d ≤ (4 : ℕ) ^ a ↔ d ≤ 4 ^ a)

/-- A precision meets the Euclidean tolerance precisely when it is at least the selected one. -/
theorem cubeAffinePrecision_le_iff (n p a : ℕ) (hn : 0 < n) :
    cubeAffinePrecision n p ≤ a ↔
      ((2 : ℝ) ^ a)⁻¹ ≤ ((2 : ℝ) ^ (3 * p))⁻¹ / Real.sqrt (coordinateDimension n : ℝ) := by
  let d := coordinateDimension n
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast coordinateDimension_pos hn
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hd)
  change 3 * p + Nat.clog 4 d ≤ a ↔
    ((2 : ℝ) ^ a)⁻¹ ≤ ((2 : ℝ) ^ (3 * p))⁻¹ / Real.sqrt (d : ℝ)
  rw [div_eq_mul_inv, ← mul_inv_rev, inv_le_inv₀ (by positivity) (by positivity)]
  have hstep (ha : 3 * p ≤ a) :
      Real.sqrt (d : ℝ) * (2 : ℝ) ^ (3 * p) ≤ (2 : ℝ) ^ a ↔
        Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ (a - 3 * p) := by
    conv_lhs => rhs; rw [← Nat.add_sub_of_le ha, pow_add]
    rw [mul_comm (Real.sqrt (d : ℝ)), mul_le_mul_iff_of_pos_left (by positivity)]
  constructor
  · intro hab
    exact (hstep (by omega)).mpr ((clog_four_iff d (a - 3 * p)).mp (by omega))
  · intro hab
    have hp : (2 : ℝ) ^ (3 * p) ≤ (2 : ℝ) ^ a := by
      exact (le_mul_of_one_le_left (by positivity) hs).trans hab
    have ha : 3 * p ≤ a := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hp
    have h := (clog_four_iff d (a - 3 * p)).mpr ((hstep ha).mp hab)
    omega

private theorem nat_square_le_two_pow (d : ℕ) : d ^ 2 ≤ 2 ^ (d + 2) := by
  have hlarge (k : ℕ) : (k + 3) ^ 2 ≤ 2 ^ (k + 3 + 2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      have hstep : (k + 1 + 3) ^ 2 ≤ (k + 3) ^ 2 * 2 := by
        nlinarith only [Nat.zero_le k, Nat.zero_le (k * k)]
      rw [show k + 1 + 3 + 2 = k + 3 + 2 + 1 by omega, pow_succ]
      exact hstep.trans (Nat.mul_le_mul_right 2 ih)
  by_cases hd : d < 3
  · interval_cases d <;> decide
  · simpa only [Nat.sub_add_cancel (by omega : 3 ≤ d)] using hlarge (d - 3)

private theorem pow_clog_four_le (d : ℕ) (hd : 0 < d) :
    2 ^ Nat.clog 4 d ≤ 2 * d := by
  by_cases h : d ≤ 1
  · rw [Nat.clog_of_right_le_one h, pow_zero]
    omega
  · have hp : 0 < Nat.clog 4 d := Nat.clog_pos (by decide) (by omega)
    have hpow := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) (by omega : 1 < d)
    have hsmall : (2 : ℕ) ^ (Nat.clog 4 d - 1) ≤ d :=
      (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 4) _).trans hpow.le
    calc
      _ = ((2 : ℕ) ^ (Nat.clog 4 d - 1)) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      _ ≤ _ := by omega

/-- The assembled Euclidean error fits the requested affine precision. -/
theorem cubeEvaluation_dimension_error_le_affine (n p : ℕ) (hn : 0 < n) :
    (coordinateDimension n : ℝ) * ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹ ≤
      ((2 : ℝ) ^ cubeAffinePrecision n p)⁻¹ := by
  let d := coordinateDimension n
  apply cubeEvaluation_scaled_error_le
  change d * 2 ^ Nat.clog 4 d ≤ 2 ^ (d + 4)
  calc
    _ ≤ d * (2 * d) := Nat.mul_le_mul_left _ (pow_clog_four_le d (coordinateDimension_pos hn))
    _ = d ^ 2 * 2 := by ring
    _ ≤ 2 ^ (d + 2) * 2 := Nat.mul_le_mul_right 2 (nat_square_le_two_pow d)
    _ = 2 ^ (d + 3) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem norm_euclidean_apply_le_of_columns {d : ℕ}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (ε : ℝ) (hε : 0 ≤ ε)
    (hcols : ∀ i, ‖L (Pi.single i 1)‖ ≤ ε) (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 (L x)‖ ≤ d * ε * ‖WithLp.toLp 2 x‖ := by
  let E := fun ij : Fin d × Fin d => L (Pi.single ij.1 1) ij.2
  have hE := norm_toLp_two_le_of_entries E ε hε (fun ij => by
    simpa only [E, Real.norm_eq_abs] using (norm_le_pi_norm _ ij.2).trans (hcols ij.1))
  simp only [Fintype.card_prod, Fintype.card_fin, ← pow_two, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg d)] at hE
  have hsum : L x = fun j => ∑ i, x i * E (i, j) := by
    change L.toLinearMap x = _
    rw [linearMap_apply_eq_sum L.toLinearMap x]
    ext j
    simp [E]
  exact (hsum ▸ euclidean_tensor_contract E x).trans
    (mul_le_mul_of_nonneg_right hE (norm_nonneg _))

/-- Convert entrywise guards to Euclidean error at the least precision,
then to the required maximum-norm affine-center tolerance. -/
theorem cubeCenterErrors_le {n p : ℕ} (hn : 0 < n)
    (v : Fin (coordinateDimension n) → ℝ)
    (L : (Fin (coordinateDimension n) → ℝ) →L[ℝ] (Fin (coordinateDimension n) → ℝ))
    (hv : ‖v‖ ≤ ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹)
    (hcols : ∀ i, ‖L (Pi.single i 1)‖ ≤ ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹) :
    ‖v‖ ≤ ((2 : ℝ) ^ (3 * p))⁻¹ ∧ ‖L‖ ≤ ((2 : ℝ) ^ (3 * p))⁻¹ := by
  let d := coordinateDimension n
  let ε := ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹
  let Eb := ((2 : ℝ) ^ cubeAffinePrecision n p)⁻¹
  let δ := ((2 : ℝ) ^ (3 * p))⁻¹
  have hd : 0 < (d : ℝ) := by exact_mod_cast coordinateDimension_pos hn
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd
  have hs₁ : 1 ≤ Real.sqrt (d : ℝ) := by
    have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast coordinateDimension_pos hn
    exact (Real.le_sqrt (by norm_num) hd.le).mpr (by simpa using h₁)
  have hsD : Real.sqrt (d : ℝ) ≤ d := by
    have hsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast (show d ≤ d ^ 2 by simpa only [pow_two] using Nat.le_mul_self d)
    exact Real.sqrt_le_iff.mpr ⟨hd.le, hsq⟩
  have hbud : (d : ℝ) * ε ≤ Eb := cubeEvaluation_dimension_error_le_affine n p hn
  have hEb : Eb * Real.sqrt (d : ℝ) ≤ δ :=
    (le_div_iff₀ hs).mp ((cubeAffinePrecision_le_iff n p _ hn).mp le_rfl)
  constructor
  · calc
      ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := norm_toLp_two_ge v
      _ ≤ Real.sqrt (d : ℝ) * ‖v‖ := norm_toLp_two_le v
      _ ≤ Real.sqrt (d : ℝ) * ε := mul_le_mul_of_nonneg_left hv hs.le
      _ ≤ (d : ℝ) * ε := mul_le_mul_of_nonneg_right hsD (by positivity)
      _ ≤ Eb := hbud
      _ ≤ Eb * Real.sqrt (d : ℝ) := le_mul_of_one_le_right (by positivity) hs₁
      _ ≤ δ := hEb
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    calc
      ‖L x‖ ≤ ‖WithLp.toLp 2 (L x)‖ := norm_toLp_two_ge _
      _ ≤ (d : ℝ) * ε * ‖WithLp.toLp 2 x‖ :=
        norm_euclidean_apply_le_of_columns L ε (by positivity) hcols x
      _ ≤ Eb * ‖WithLp.toLp 2 x‖ := mul_le_mul_of_nonneg_right hbud (norm_nonneg _)
      _ ≤ Eb * (Real.sqrt (d : ℝ) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toLp_two_le x) (by positivity)
      _ = (Eb * Real.sqrt (d : ℝ)) * ‖x‖ := (mul_assoc ..).symm
      _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right hEb (norm_nonneg _)

end Sandwich
