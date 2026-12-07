import SchubertSandwich.Paper.IntegerConditioning
import SchubertSandwich.CubeCovers.InverseBox
import SchubertSandwich.LinearProgramming.Matrix.InverseOuterFP

/-! # Closed inverse-box membership by integer comparisons -/

namespace Sandwich

open CubeCovers LinearProgramming Matrix

private theorem inverseBox_cast_rows {d : ℕ} (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (r e : ℚ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (t : Fin d → ℚ) :
    (fun i => (t i : ℝ)) ∈ inverseBox data.realValue (data.realEquiv hdet) (r : ℝ) (e : ℝ) ↔
      ∀ i, ∃ j, |(rationalMatrixInverse data.linear *ᵥ (t - data.value)) i| ≤
        r + (∑ k, |rationalMatrixInverse data.linear j k|) * e := by
  have ht : (fun i => (t i : ℝ)) - data.realValue =
      fun i => ((t - data.value) i : ℝ) := by
    ext i
    simp only [Pi.sub_apply, RationalAffineData.realValue, Rat.cast_sub]
  have hmargin : (r : ℝ) + (data.inverseNorm : ℝ) * (e : ℝ) =
      ((r + data.inverseNorm * e : ℚ) : ℝ) := by
    simp only [Rat.cast_add, Rat.cast_mul]
  change ‖data.realInverse ((fun i => (t i : ℝ)) - data.realValue)‖ ≤
    (r : ℝ) + ‖data.realInverse‖ * (e : ℝ) ↔ _
  rw [ht, data.realInverse_cast, ← data.cast_inverseNorm, hmargin, norm_castVector_le_iff]
  have hnonneg : 0 ≤ r + data.inverseNorm * e :=
    add_nonneg hr (mul_nonneg data.inverseNorm_nonneg he)
  have hle (j : Fin d) :
      r + (∑ k, |rationalMatrixInverse data.linear j k|) * e ≤ r + data.inverseNorm * e :=
    add_le_add_right (mul_le_mul_of_nonneg_right (rowSum_le_rationalRowSumMax _ j) he) r
  constructor
  · intro h i
    rcases rationalRowSumMax_eq_zero_or_row (rationalMatrixInverse data.linear) with hz | ⟨j, hj⟩
    · have hzero : data.inverseNorm = 0 := hz
      have hs : (∑ k, |rationalMatrixInverse data.linear i k|) = 0 :=
        le_antisymm ((rowSum_le_rationalRowSumMax _ i).trans_eq hzero)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      refine ⟨i, ?_⟩
      simpa only [hs, hzero] using h.2 i
    · have hs : data.inverseNorm = ∑ k, |rationalMatrixInverse data.linear j k| := hj
      exact ⟨j, hs ▸ h.2 i⟩
  · intro h
    exact ⟨hnonneg, fun i => let ⟨j, hj⟩ := h i; hj.trans (hle j)⟩

/-- With the common coefficient denominator, inverse-box membership is the cleared closed test. -/
theorem mem_inverseBox_iff_integer {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : 0 < D)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : data.linear.det ≠ 0)
    (V T : ℕ → ℤ) (hV : ∀ i : Fin d, data.value i = (V i : ℚ) / (D : ℚ))
    (R E : ℤ) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    (fun i : Fin d => (((T i : ℚ) / D : ℚ) : ℝ)) ∈
      inverseBox data.realValue (data.realEquiv hdet) (↑((R : ℚ) / D)) (↑((E : ℚ) / D)) ↔
    inverseOuterTest B d D R E (fun i => T i - V i) := by
  have hD' : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr hD
  have hB' : (Matrix.of fun i j : Fin d => B i j).det ≠ 0 :=
    (rationalAffine_det_iff data B D (ne_of_gt hD) hB).mp hdet
  have hden : (0 : ℚ) < (inverseDen B d : ℚ) :=
    Int.cast_pos.mpr ((inverseDen_pos_iff B d).mpr hB')
  rw [inverseBox_cast_rows data hdet _ _ (div_nonneg (by exact_mod_cast hR) hD'.le)
    (div_nonneg (by exact_mod_cast hE) hD'.le)]
  have hclear (i j : Fin d) :
      |(rationalMatrixInverse data.linear *ᵥ
          ((fun k : Fin d => (T k : ℚ) / D) - data.value)) i| ≤
          (R : ℚ) / D + (∑ k, |rationalMatrixInverse data.linear j k|) * ((E : ℚ) / D) ↔
      |safeInverseMulVecNum B d D (fun k => T k - V k) i| ≤
        safeInverseDen B d * R + safeInverseRowSum B d D j * E := by
    rw [rationalAffine_inverse_action data B D (ne_of_gt hD) hB hB' V T hV i,
      rationalAffine_inverse_rows data B D (ne_of_gt hD) hB hB' j,
      abs_div, abs_of_pos (mul_pos hden hD'),
      safeInverseMulVecNum_of_regular B d D _ _ hB',
      safeInverseRowSum_of_regular B d D _ hB', safeInverseDen_of_regular B d hB']
    have hright : (R : ℚ) / D + ((inverseRowSum B d D j : ℚ) / inverseDen B d) *
        ((E : ℚ) / D) =
      ((inverseDen B d * R + inverseRowSum B d D j * E : ℤ) : ℚ) /
        ((inverseDen B d : ℚ) * D) := by
      push_cast
      field_simp [hden.ne', hD'.ne']
    rw [hright, div_le_div_iff_of_pos_right (mul_pos hden hD')]
    norm_cast
  constructor
  · intro h i hi
    obtain ⟨j, hj⟩ := h ⟨i, hi⟩
    exact ⟨j, j.isLt, (hclear ⟨i, hi⟩ j).mp hj⟩
  · intro h i
    obtain ⟨j, hj, hij⟩ := h i i.isLt
    exact ⟨⟨j, hj⟩, (hclear i ⟨j, hj⟩).mpr hij⟩

end Sandwich
