import SchubertSandwich.LinearProgramming.Matrix.RowReductionNormal
import SchubertSandwich.LinearProgramming.Matrix.RowReductionRelations

/-!
# Thin-row bounds from failed conditioning

A singular matrix has an exact normalized kernel row. Otherwise the selected inverse row
has maximal one-norm, and its largest absolute entry converts failed conditioning into a
bound on the action of the normalized row.
-/

open Matrix
open scoped BigOperators

namespace LinearProgramming

/-- For a singular matrix the computed normalized row annihilates the original matrix. -/
theorem slabNormal_vecMul_eq_zero_of_det_eq_zero {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d) (hdet : A.det = 0) :
    slabNormal A ᵥ* A = 0 := by
  have hdet' : (Matrix.of fun i j : Fin d => matrixEntry A i j).det = 0 := by
    rwa [of_matrixEntry]
  have hkernel := firstFreeVector_vecMul_eq_zero hd hdet'
  rw [of_matrixEntry] at hkernel
  have hv : slabVector A = firstFreeVector (matrixEntry A) d := by
    simp only [slabVector, ite_eq_left hdet]
  have hnorm : slabNormal A = (rowMaxAbs (slabVector A))⁻¹ • slabVector A := by
    funext i
    simp only [slabNormal, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hnorm, Matrix.smul_vecMul, hv, hkernel, smul_zero]

/-- A failed inverse-row conditioning test bounds the action of the computed normal. -/
theorem slabNormal_row_bound_of_not_conditioned {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d) (hdet : A.det ≠ 0) (σ : ℚ)
    (hbad : ¬∀ i, (∑ j, |A⁻¹ i j|) * σ ≤ 1 / 4) :
    (∑ j, |(slabNormal A ᵥ* A) j|) < 4 * d * σ := by
  classical
  obtain ⟨i, hi⟩ := exists_firstMaxIndex (fun i => ∑ j, |A⁻¹ i j|) hd
  have hv : slabVector A = A⁻¹ i := by
    simp only [slabVector, ite_eq_right hdet, hi, Option.elim_some]
  let S := rowMaxAbs (A⁻¹ i)
  have hS : 0 < S := by
    have hn := slabVector_ne_zero A hd
    rw [hv] at hn
    exact rowMaxAbs_pos hn
  let a := ∑ j, |A⁻¹ i j|
  have haS : a ≤ (d : ℚ) * S := by
    calc
      ∑ j, |A⁻¹ i j| ≤ ∑ _ : Fin d, S := by
        apply Finset.sum_le_sum
        intro j _
        exact abs_le_rowMaxAbs _ j
      _ = (d : ℚ) * S := by simp
  obtain ⟨j, hj⟩ := not_forall.mp hbad
  have hfail : 1 / 4 < (∑ l, |A⁻¹ j l|) * σ := lt_of_not_ge hj
  have hσ : 0 < σ := by
    by_contra hnonpos
    have hprod : (∑ l, |A⁻¹ j l|) * σ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (le_of_not_gt hnonpos)
    linarith
  have hmax : (∑ l, |A⁻¹ j l|) ≤ a := firstMaxIndex_max hi j
  have haσ : 1 / 4 < a * σ := hfail.trans_le
    (mul_le_mul_of_nonneg_right hmax hσ.le)
  have hnormal (j : Fin d) : slabNormal A j = A⁻¹ i j / S := by
    simp only [slabNormal, hv, S]
  have hrow (j : Fin d) : (slabNormal A ᵥ* A) j = (1 : Matrix (Fin d) (Fin d) ℚ) i j / S := by
    change (∑ k, slabNormal A k * A k j) = _
    simp only [hnormal]
    have hquot : (∑ k, A⁻¹ i k / S * A k j) = (∑ k, A⁻¹ i k * A k j) / S := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hquot]
    change (A⁻¹ * A) i j / S = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
  have haction : (∑ j, |(slabNormal A ᵥ* A) j|) = 1 / S := by
    simp only [hrow, Matrix.one_apply, ite_div, zero_div, abs_ite, abs_zero]
    simp only [abs_div, abs_one, abs_of_pos hS, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [haction]
  apply (div_lt_iff₀ hS).mpr
  nlinarith [mul_le_mul_of_nonneg_right haS hσ.le]

/-- Singularity or failed inverse conditioning gives the uniform normalized-row bound. -/
theorem slabNormal_bad_row_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (hd : 0 < d) (σ : ℚ) (hσ : 0 ≤ σ)
    (hbad : A.det = 0 ∨ ¬∀ i, (∑ j, |A⁻¹ i j|) * σ ≤ 1 / 4) :
    (∑ j, |(slabNormal A ᵥ* A) j|) ≤ 4 * d * σ := by
  by_cases hdet : A.det = 0
  · rw [slabNormal_vecMul_eq_zero_of_det_eq_zero A hd hdet]
    simpa only [Pi.zero_apply, abs_zero, Finset.sum_const_zero] using
      (mul_nonneg (show (0 : ℚ) ≤ 4 * d by positivity) hσ)
  · exact (slabNormal_row_bound_of_not_conditioned A hd hdet σ (hbad.resolve_left hdet)).le

end LinearProgramming
