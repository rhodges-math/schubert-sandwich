import SchubertSandwich.CubeCovers.RationalTests
import SchubertSandwich.LinearProgramming.Matrix.Inverse

/-! # Integer inverse numerators for exact affine predicates

The canonical rational coefficient data use the existing integer inverse
construction. Positivity of its Gram denominator clears every comparison.
-/

namespace Sandwich

open CubeCovers LinearProgramming Matrix

/-- Nonsingularity of common-denominator rational coefficients is exactly integer nonsingularity. -/
theorem rationalAffine_det_iff {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ)) :
    data.linear.det ≠ 0 ↔ (Matrix.of fun i j : Fin d => B i j).det ≠ 0 := by
  let Q : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (B i j : ℚ)
  have hscale : data.linear = (D : ℚ)⁻¹ • Q := by
    ext i j
    simpa only [Matrix.smul_apply, smul_eq_mul, Q, of_apply, div_eq_mul_inv, mul_comm]
      using hB i j
  have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hc := det_intCast (Matrix.of fun i j : Fin d => B i j)
  change ((Matrix.of fun i j : Fin d => B i j).det : ℚ) = Q.det at hc
  rw [hscale, det_smul]
  have hfactor : (D : ℚ)⁻¹ ^ Fintype.card (Fin d) ≠ 0 := pow_ne_zero _ (inv_ne_zero hD')
  rw [mul_ne_zero_iff, and_iff_right hfactor, ← hc]
  exact Int.cast_ne_zero

/-- The inverse of the canonical rational coefficients has the concrete integer numerator matrix. -/
theorem rationalAffine_inverse_eq {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    rationalMatrixInverse data.linear =
      Matrix.of fun i j : Fin d => (inverseNum B d D i j : ℚ) / inverseDen B d := by
  have hlinear : data.linear = Matrix.of fun i j : Fin d => (B i j : ℚ) / (D : ℚ) :=
    Matrix.ext hB
  rw [rationalMatrixInverse_eq_inv, hlinear]
  exact inverse_div_eq B d D hD hdet

/-- Rational inverse-row sums are integer row sums over the same positive Gram denominator. -/
theorem rationalAffine_inverse_rows {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) (i : Fin d) :
    (∑ j, |rationalMatrixInverse data.linear i j|) =
      (inverseRowSum B d D i : ℚ) / inverseDen B d := by
  have hden : (0 : ℚ) < (inverseDen B d : ℚ) :=
    Int.cast_pos.mpr ((inverseDen_pos_iff B d).mpr hdet)
  rw [rationalAffine_inverse_eq data B D hD hB hdet]
  simp only [of_apply, abs_div, abs_of_pos hden, ← Finset.sum_div,
    inverseRowSum, Int.cast_sum, Int.cast_abs]

/-- Applying the rational inverse to target-minus-value uses the integer action numerator. -/
theorem rationalAffine_inverse_action {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0)
    (V T : ℕ → ℤ) (hV : ∀ i : Fin d, data.value i = (V i : ℚ) / (D : ℚ))
    (i : Fin d) :
    (rationalMatrixInverse data.linear *ᵥ
      ((fun j : Fin d => (T j : ℚ) / (D : ℚ)) - data.value)) i =
      (inverseMulVecNum B d D (fun j => T j - V j) i : ℚ) /
        ((inverseDen B d : ℚ) * D) := by
  rw [rationalAffine_inverse_eq data B D hD hB hdet]
  simp only [Matrix.mulVec, dotProduct, of_apply, Pi.sub_apply, hV, ← sub_div,
    div_mul_div_comm, ← Finset.sum_div, inverseMulVecNum, Int.cast_sum,
    Int.cast_mul, Int.cast_sub]

/-- Conditioning is exactly a nonsingularity guard and integer inverse-row inequalities. -/
theorem rationalGood_iff_integer_rows {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (δ K h : ℚ) (b q : ℤ) (hq : 0 < q) (hb : 0 ≤ b)
    (hbudget : δ + K * h = (b : ℚ) / (q : ℚ)) :
    data.RationalGood δ K h ↔
      (Matrix.of fun i j : Fin d => B i j).det ≠ 0 ∧
        ∀ i : Fin d, 4 * inverseRowSum B d D i * b ≤ inverseDen B d * q := by
  have hbudget' : 0 ≤ δ + K * h := by
    rw [hbudget]
    exact div_nonneg (by exact_mod_cast hb) (by exact_mod_cast hq.le)
  rw [data.rationalGood_iff_rows δ K h hbudget', rationalAffine_det_iff data B D hD hB]
  apply and_congr_right
  intro hdet
  apply forall_congr'
  intro i
  rw [rationalAffine_inverse_rows data B D hD hB hdet i, hbudget]
  have hden : (0 : ℚ) < (inverseDen B d : ℚ) :=
    Int.cast_pos.mpr ((inverseDen_pos_iff B d).mpr hdet)
  have hq' : (0 : ℚ) < (q : ℚ) := Int.cast_pos.mpr hq
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hden hq')]
  have hcross :
      (inverseRowSum B d D i : ℚ) * b ≤ 1 / 4 * ((inverseDen B d : ℚ) * q) ↔
        4 * (inverseRowSum B d D i : ℚ) * b ≤ (inverseDen B d : ℚ) * q := by
    constructor <;> intro hineq <;> linarith only [hineq]
  exact hcross.trans (by norm_cast)

/-- Strict inner membership is exactly the guarded integer row and coordinate-pair test. -/
theorem rationalInner_iff_integer_rows {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0)
    (V T : ℕ → ℤ) (hV : ∀ i : Fin d, data.value i = (V i : ℚ) / (D : ℚ))
    (R E : ℤ) (hE : 0 ≤ E) :
    data.RationalInner ((R : ℚ) / D) ((E : ℚ) / D) (fun j => (T j : ℚ) / D) ↔
      0 < R ∧
      (∀ j : Fin d, 2 * inverseRowSum B d D j * E < inverseDen B d * R) ∧
      (∀ i : Fin d, |inverseMulVecNum B d D (fun j => T j - V j) i| <
        inverseDen B d * R) ∧
      ∀ i j : Fin d, |inverseMulVecNum B d D (fun k => T k - V k) i| +
        2 * inverseRowSum B d D j * E < inverseDen B d * R := by
  have hD' : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr hD
  have hden : (0 : ℚ) < (inverseDen B d : ℚ) :=
    Int.cast_pos.mpr ((inverseDen_pos_iff B d).mpr hdet)
  have hproduct := mul_pos hden hD'
  have he : (0 : ℚ) ≤ (E : ℚ) / D :=
    div_nonneg (by exact_mod_cast hE) hD'.le
  have hr : (0 : ℚ) < (R : ℚ) / D ↔ 0 < R := by
    calc
      (0 : ℚ) < (R : ℚ) / D ↔ (0 : ℚ) < (R : ℚ) := by
        simpa only [zero_div] using
          (show (0 : ℚ) / D < (R : ℚ) / D ↔ (0 : ℚ) < (R : ℚ) from
            div_lt_div_iff_of_pos_right hD')
      _ ↔ 0 < R := by norm_cast
  have hclear (z : ℤ) :
      (z : ℚ) / ((inverseDen B d : ℚ) * D) < (R : ℚ) / D ↔ z < inverseDen B d * R := by
    have hR : (R : ℚ) / D = ((inverseDen B d * R : ℤ) : ℚ) /
        ((inverseDen B d : ℚ) * D) := by
      push_cast
      field_simp
    rw [hR, div_lt_div_iff_of_pos_right hproduct]
    norm_cast
  have hrows (j : Fin d) :
      2 * (∑ k, |rationalMatrixInverse data.linear j k|) * ((E : ℚ) / D) =
        ((2 * inverseRowSum B d D j * E : ℤ) : ℚ) /
          ((inverseDen B d : ℚ) * D) := by
    rw [rationalAffine_inverse_rows data B D (ne_of_gt hD) hB hdet j]
    push_cast
    ring
  have hcoordinates (i : Fin d) :
      |(rationalMatrixInverse data.linear *ᵥ
        ((fun j : Fin d => (T j : ℚ) / D) - data.value)) i| =
        ((|inverseMulVecNum B d D (fun j => T j - V j) i| : ℤ) : ℚ) /
          ((inverseDen B d : ℚ) * D) := by
    rw [rationalAffine_inverse_action data B D (ne_of_gt hD) hB hdet V T hV i,
      abs_div, abs_of_pos hproduct, Int.cast_abs]
  rw [data.rationalInner_iff_row_pairs _ _ he _, hr]
  apply and_congr Iff.rfl
  apply and_congr
  · exact forall_congr' fun j => by rw [hrows]; exact hclear _
  · apply and_congr
    · exact forall_congr' fun i => by rw [hcoordinates]; exact hclear _
    · exact forall_congr' fun i => forall_congr' fun j => by
        rw [hcoordinates, hrows, ← add_div]
        simpa only [Int.cast_add] using
          hclear (|inverseMulVecNum B d D (fun k => T k - V k) i| +
            2 * inverseRowSum B d D j * E)

end Sandwich
