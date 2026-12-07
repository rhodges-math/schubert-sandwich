import SchubertSandwich.Paper.CompressionSlabAgreement

/-! # Clearing the normalized bad-case row

The normal numerator has its existing positive maximum denominator. Multiplication by `D`
clears the coefficient matrix as well, giving the same exact bad-case tolerance used by the
integer slab predicate.
-/

noncomputable section

namespace Sandwich

open CubeCovers Complexity LinearProgramming Matrix
open scoped BigOperators

/-- The rational normal has its existing positive integer normalization denominator. -/
theorem compressionNormal_eq {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ)) (i : Fin d) :
    slabNormal data.linear i =
      (slabNormalNumerator B d D i : ℚ) / (slabNormalScale B d D : ℚ) := by
  have hmat : data.linear = Matrix.of fun i j : Fin d => (B i j : ℚ) / (D : ℚ) := by
    ext i j
    exact hB i j
  rw [hmat]
  exact slabNormal_eq_num_div_scale B d D hd hD i

/-- The bad homogeneous row is the normalized rational row times its positive common factor. -/
theorem compressionSlabRow_bad_eq {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (row : ℕ) (negative : Bool) (i : Fin d) :
    (compressionSlabRow B d D 0 row negative i : ℚ) =
      (slabNormalScale B d D : ℚ) * D * slabNormal data.linear i := by
  have hN : (slabNormalScale B d D : ℚ) ≠ 0 := by
    exact_mod_cast (slabNormalScale_pos B d D hd hD).ne'
  simp only [compressionSlabRow, ite_true, Int.cast_mul]
  rw [compressionNormal_eq hd data B D hD hB]
  field_simp

private theorem compressionNormalAction_cast (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (j : Fin d) :
    (compressionNormalAction B d D j : ℚ) =
      ∑ i : Fin d, (slabNormalNumerator B d D i : ℚ) * (B i j : ℚ) := by
  rw [compressionNormalAction, ite_eq_left j.isLt, slabDot]
  simp only [Int.cast_sum, Int.cast_mul]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => (slabNormalNumerator B d D i : ℚ) * (B i j : ℚ)) d).symm

/-- A normalized normal's coefficient-column action is the exact integer action over `N D`. -/
theorem compressionNormalAction_eq {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ)) (j : Fin d) :
    (slabNormal data.linear ᵥ* data.linear) j =
      (compressionNormalAction B d D j : ℚ) / ((slabNormalScale B d D : ℚ) * D) := by
  have hN : (slabNormalScale B d D : ℚ) ≠ 0 := by
    exact_mod_cast (slabNormalScale_pos B d D hd hD).ne'
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [compressionNormalAction_cast]
  change (∑ i, slabNormal data.linear i * data.linear i j) = _
  simp_rw [compressionNormal_eq hd data B D hD hB, hB]
  calc
    _ = ∑ i : Fin d,
        ((slabNormalNumerator B d D i : ℚ) * (B i j : ℚ)) /
          ((slabNormalScale B d D : ℚ) * D) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem cast_slabOneNorm (d : ℕ) (v : ℕ → ℤ) :
    (slabOneNorm d v : ℚ) = ∑ i : Fin d, |(v i : ℚ)| := by
  unfold slabOneNorm
  simp only [Int.cast_sum, Int.cast_abs]
  exact (Fin.sum_univ_eq_sum_range (fun i => |(v i : ℚ)|) d).symm

/-- The normalized normal's one-norm is the integer numerator one-norm over its positive scale. -/
theorem compressionNormal_oneNorm {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ)) :
    (∑ i, |slabNormal data.linear i|) =
      (slabOneNorm d (slabNormalNumerator B d D) : ℚ) / (slabNormalScale B d D : ℚ) := by
  have hN : (0 : ℚ) < slabNormalScale B d D := by
    exact_mod_cast slabNormalScale_pos B d D hd hD
  rw [cast_slabOneNorm]
  simp_rw [compressionNormal_eq hd data B D hD hB, abs_div, abs_of_pos hN]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The normalized normal's action one-norm is its integer column-action one-norm over `N D`. -/
theorem compressionNormalAction_oneNorm {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ)) :
    (∑ j, |(slabNormal data.linear ᵥ* data.linear) j|) =
      (slabOneNorm d (compressionNormalAction B d D) : ℚ) /
        ((slabNormalScale B d D : ℚ) * D) := by
  have hN : (0 : ℚ) < slabNormalScale B d D := by
    exact_mod_cast slabNormalScale_pos B d D hd hD
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  rw [cast_slabOneNorm]
  simp_rw [compressionNormalAction_eq hd data B D hD hB, abs_div,
    abs_of_pos (mul_pos hN hDQ)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- The bad-case endpoint is exactly its rational tolerance times the positive factor `N D²`. -/
theorem compressionSlabBadRhs_eq {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D R E : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ)) :
    (compressionSlabBadRhs B d D R E : ℚ) =
      (slabNormalScale B d D : ℚ) * (D : ℚ) ^ 2 *
        DiscrepancySlab.badTolerance data.linear (slabNormal data.linear)
          (2 * (R : ℚ) / (D : ℚ)) ((E : ℚ) / (D : ℚ)) := by
  have hN : (slabNormalScale B d D : ℚ) ≠ 0 := by
    exact_mod_cast (slabNormalScale_pos B d D hd hD).ne'
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold DiscrepancySlab.badTolerance
  rw [compressionNormalAction_oneNorm hd data B D hD hB,
    compressionNormal_oneNorm hd data B D hD hB]
  simp only [compressionSlabBadRhs, Int.cast_add, Int.cast_mul]
  field_simp

end Sandwich
