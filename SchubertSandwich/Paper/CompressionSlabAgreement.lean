import SchubertSandwich.Paper.CompressionSlabData
import SchubertSandwich.Paper.IntegerConditioning
import Mathlib.Tactic.FieldSimp

/-! # Exact rational meaning of homogeneous discrepancy fields

The common positive inverse denominator clears good-row inequalities. The largest inverse
row sum is computed by the bounded maximum and is exactly that denominator times the
rational inverse norm.
-/

noncomputable section

namespace Sandwich

open CubeCovers Complexity LinearProgramming Matrix
open scoped BigOperators

/-- The computed maximum inverse-row numerator is nonnegative on every input. -/
theorem compressionInverseRowMax_nonneg (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) :
    0 ≤ compressionInverseRowMax B d D := by
  unfold compressionInverseRowMax safeInverseRowSum
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Dividing the maximum row numerator by its positive denominator gives the inverse norm. -/
theorem compressionInverseRowMax_eq_norm {d : ℕ} (hd : 0 < d)
    (data : RationalAffineData d) (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    data.inverseNorm = (compressionInverseRowMax B d D : ℚ) / (safeInverseDen B d : ℚ) := by
  let j : Fin d := ⟨argmaxIdx (safeInverseRowSum B d D) d, argmaxIdx_lt _ hd⟩
  have hden : (0 : ℚ) < safeInverseDen B d := by exact_mod_cast safeInverseDen_pos B d
  have hrows (i : Fin d) : (∑ k, |rationalMatrixInverse data.linear i k|) =
      (safeInverseRowSum B d D i : ℚ) / (safeInverseDen B d : ℚ) := by
    rw [safeInverseRowSum_of_regular B d D i hdet, safeInverseDen_of_regular B d hdet]
    exact rationalAffine_inverse_rows data B D hD hB hdet i
  have hrowj : (∑ k, |rationalMatrixInverse data.linear j k|) =
      (compressionInverseRowMax B d D : ℚ) / (safeInverseDen B d : ℚ) := hrows j
  have hmax (i : Fin d) : (∑ k, |rationalMatrixInverse data.linear i k|) ≤
      (compressionInverseRowMax B d D : ℚ) / (safeInverseDen B d : ℚ) := by
    rw [hrows i]
    apply (div_le_div_iff_of_pos_right hden).2
    exact_mod_cast le_argmaxIdx (safeInverseRowSum B d D) i.isLt
  apply le_antisymm
  · change rationalRowSumMax (rationalMatrixInverse data.linear) ≤ _
    unfold rationalRowSumMax
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact div_nonneg (by exact_mod_cast compressionInverseRowMax_nonneg B d D) hden.le
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmax i
  · rw [← hrowj]
    exact rowSum_le_rationalRowSumMax (rationalMatrixInverse data.linear) j

/-- The cleared small-case comparison is exactly the rational inverse-norm comparison. -/
theorem compressionSlabSmall_iff {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D R : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    (compressionInverseRowMax B d D) ^ 2 * (2 * R) ≤ (safeInverseDen B d) ^ 2 * D ↔
      data.inverseNorm ^ 2 * (2 * (R : ℚ) / (D : ℚ)) ≤ 1 := by
  have hden : (0 : ℚ) < safeInverseDen B d := by exact_mod_cast safeInverseDen_pos B d
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  rw [compressionInverseRowMax_eq_norm hd data B D hD.ne' hB hdet]
  have heq : ((compressionInverseRowMax B d D : ℚ) / safeInverseDen B d) ^ 2 *
      (2 * (R : ℚ) / (D : ℚ)) =
      ((compressionInverseRowMax B d D : ℚ) ^ 2 * (2 * R)) /
        ((safeInverseDen B d : ℚ) ^ 2 * D) := by field_simp
  rw [heq, div_le_iff₀ (mul_pos (pow_pos hden 2) hDQ), one_mul]
  exact_mod_cast Iff.rfl

/-- Each active inverse entry is the corresponding total integer numerator over its denominator. -/
theorem compressionInverse_entry {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) (j i : Fin d) :
    rationalMatrixInverse data.linear j i =
      (safeInverseNum B d D j i : ℚ) / (safeInverseDen B d : ℚ) := by
  rw [safeInverseNum_of_regular B d D j i hdet i.isLt,
    safeInverseDen_of_regular B d hdet, rationalAffine_inverse_eq data B D hD hB hdet]
  rfl

/-- The small-case integer row is the signed rational inverse row times its positive denominator. -/
theorem compressionSlabRow_small_eq {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0)
    (j i : Fin d) (negative : Bool) :
    (compressionSlabRow B d D 1 j negative i : ℚ) =
      (safeInverseDen B d : ℚ) * DiscrepancySlab.signedInverseRow data j negative i := by
  have hentry := compressionInverse_entry data B D hD hB hdet j i
  have hden : (safeInverseDen B d : ℚ) ≠ 0 := by exact_mod_cast (safeInverseDen_pos B d).ne'
  cases negative <;>
    simp only [compressionSlabRow, Nat.one_ne_zero, ite_false, true_and,
      Bool.false_eq_true, ite_true, DiscrepancySlab.signedInverseRow, Pi.neg_apply,
      Int.cast_neg] <;> rw [hentry] <;> field_simp

/-- The large-case integer row is the rational inverse row times its positive denominator. -/
theorem compressionSlabRow_large_eq {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0)
    (j i : Fin d) (negative : Bool) :
    (compressionSlabRow B d D 2 j negative i : ℚ) =
      (safeInverseDen B d : ℚ) * rationalMatrixInverse data.linear j i := by
  have hentry := compressionInverse_entry data B D hD hB hdet j i
  have hden : (safeInverseDen B d : ℚ) ≠ 0 := by exact_mod_cast (safeInverseDen_pos B d).ne'
  simp only [compressionSlabRow, OfNat.ofNat_ne_zero, ite_false, OfNat.ofNat_ne_one, false_and]
  rw [hentry]
  field_simp

/-- The common integer ambient radius is exactly the rational ambient radius times `D`. -/
theorem compressionSlabRadius_eq (D R K : ℤ) (hD : D ≠ 0) :
    (compressionSlabRadius K R : ℚ) =
      (D : ℚ) * ((K : ℚ) + 1) * (2 * (R : ℚ) / (D : ℚ)) := by
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  simp only [compressionSlabRadius, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one]
  field_simp

/-- The common upper endpoint is the exact rational good outer bound after homogeneous clearing. -/
theorem compressionSlabUpper_eq_good {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D R E : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0)
    (caseTag : ℕ) (htag : caseTag ≠ 0) :
    (compressionSlabUpper B d D R E caseTag : ℚ) =
      (safeInverseDen B d : ℚ) * D * DiscrepancySlab.goodOuterBound data
        (2 * (R : ℚ) / (D : ℚ)) ((E : ℚ) / (D : ℚ)) := by
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hden : (safeInverseDen B d : ℚ) ≠ 0 := by exact_mod_cast (safeInverseDen_pos B d).ne'
  simp only [compressionSlabUpper, ite_eq_right htag, Int.cast_add, Int.cast_mul]
  unfold DiscrepancySlab.goodOuterBound
  rw [compressionInverseRowMax_eq_norm hd data B D hD hB hdet]
  field_simp

/-- The narrow-case lower endpoint clears the exact strict-inner cutoff. -/
theorem compressionSlabLower_eq_small {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D R E : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    (compressionSlabLower B d D R E 1 : ℚ) =
      (safeInverseDen B d : ℚ) * D * DiscrepancySlab.goodCutoff data
        (2 * (R : ℚ) / (D : ℚ)) ((E : ℚ) / (D : ℚ)) := by
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hden : (safeInverseDen B d : ℚ) ≠ 0 := by exact_mod_cast (safeInverseDen_pos B d).ne'
  simp only [compressionSlabLower, Nat.one_ne_zero, ite_false, ite_true,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  unfold DiscrepancySlab.goodCutoff
  rw [compressionInverseRowMax_eq_norm hd data B D hD hB hdet]
  field_simp

/-- The wide-case lower endpoint is the negative of the same homogeneous outer endpoint. -/
theorem compressionSlabLower_eq_large {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D R E : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    (compressionSlabLower B d D R E 2 : ℚ) =
      (safeInverseDen B d : ℚ) * D *
        (-DiscrepancySlab.goodOuterBound data (2 * (R : ℚ) / (D : ℚ)) ((E : ℚ) / (D : ℚ))) := by
  have hu := compressionSlabUpper_eq_good hd data B D R E hD hB hdet 2 (by omega)
  have hl : compressionSlabLower B d D R E 2 = -compressionSlabUpper B d D R E 2 := by
    simp only [compressionSlabLower, compressionSlabUpper, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, ite_false]
  rw [hl, Int.cast_neg, hu]
  ring

end Sandwich
