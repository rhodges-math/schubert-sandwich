import SchubertSandwich.CubeCovers.DiscrepancySlab
import SchubertSandwich.CubeCovers.RationalAffine

/-! # Quantitative pivots in inverse rows

An inverse row paired with its matrix column gives one. This identity provides a lower
bound for its largest absolute entry. A maximal inverse row also bounds that entry by the
inverse infinity norm divided by dimension.
-/

open Matrix
open scoped BigOperators

namespace CubeCovers

/-- A first maximal absolute row-sum coordinate attains the rational matrix norm. -/
theorem rationalRowSumMax_eq_of_firstAbsMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    {i : Fin m} (hi : IsFirstAbsMax (fun i => ∑ j, |A i j|) i) :
    rationalRowSumMax A = ∑ j, |A i j| := by
  apply le_antisymm
  · unfold rationalRowSumMax
    apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with hzero | hrow
    · subst x
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hrow
      have hmax := hi.1 j
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg (A j k)),
        abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg (A i k))] at hmax
      exact hmax
  · exact rowSum_le_rationalRowSumMax A i

/-- Each row of an invertible matrix's inverse is nonzero. -/
theorem inverseRow_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.det ≠ 0)
    (j : Fin d) : A⁻¹ j ≠ 0 := by
  intro hz
  have hprod := congrArg (fun M : Matrix (Fin d) (Fin d) ℚ => M j j)
    (Matrix.nonsing_inv_mul (A := A) (isUnit_iff_ne_zero.mpr hA))
  simp only [Matrix.mul_apply, hz, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Matrix.one_apply_eq] at hprod
  exact zero_ne_one hprod

/-- A maximal coordinate controls a row's complete absolute sum by dimension. -/
theorem rowSum_le_dim_mul_pivot {d : ℕ} (v : Fin d → ℚ) (pivot : Fin d)
    (hp : IsFirstAbsMax v pivot) : (∑ i, |v i|) ≤ d * |v pivot| := by
  calc
    (∑ i, |v i|) ≤ ∑ _ : Fin d, |v pivot| := Finset.sum_le_sum fun i _ => hp.1 i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem vecMul_absSum_le {d : ℕ} (v : Fin d → ℚ)
    (A : Matrix (Fin d) (Fin d) ℚ) (M : ℚ) (hbound : ∀ i, (∑ j, |A i j|) ≤ M) :
    (∑ j, |(v ᵥ* A) j|) ≤ (∑ i, |v i|) * M := by
  calc
    _ ≤ ∑ j, ∑ i, |v i| * |A i j| := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.vecMul, dotProduct, abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun i => v i * A i j) Finset.univ)
    _ = ∑ i, |v i| * (∑ j, |A i j|) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)

/-- A signed inverse row has unit row-action norm and controls the pivot size. -/
theorem inverseRow_absSum_bounds {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.det ≠ 0)
    (M : ℚ) (hbound : ∀ i, (∑ j, |A i j|) ≤ M) (hM : 0 ≤ M)
    (j pivot : Fin d) (negative : Bool) :
    let ν := if negative then -A⁻¹ j else A⁻¹ j
    IsFirstAbsMax ν pivot →
      (1 : ℚ) = ∑ i, |(ν ᵥ* A) i| ∧
      (∑ i, |(ν ᵥ* A) i|) ≤ (∑ i, |ν i|) * M ∧
      (∑ i, |ν i|) * M ≤ d * |ν pivot| * M := by
  intro ν hp
  have hrow : A⁻¹ j ᵥ* A = (1 : Matrix (Fin d) (Fin d) ℚ) j := by
    funext i
    exact congrFun (congrFun (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)) j) i
  have hone : (∑ i, |(ν ᵥ* A) i|) = 1 := by
    cases negative <;>
      simp only [ν, Bool.false_eq_true, ite_false, ite_true, Matrix.neg_vecMul, hrow,
        Pi.neg_apply, abs_neg, Matrix.one_apply, apply_ite abs, abs_one, abs_zero] <;>
      simp
  exact ⟨hone.symm, vecMul_absSum_le ν A M hbound,
    mul_le_mul_of_nonneg_right (rowSum_le_dim_mul_pivot ν pivot hp) hM⟩

/-- The largest inverse-row entry is at least the reciprocal of dimension times matrix norm. -/
theorem inverseRow_pivot_lower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.det ≠ 0)
    (M : ℚ) (hbound : ∀ i, (∑ j, |A i j|) ≤ M)
    (j pivot : Fin d) (hp : IsFirstAbsMax (A⁻¹ j) pivot) :
    (1 : ℚ) ≤ d * M * |A⁻¹ j pivot| := by
  have hM := (Finset.sum_nonneg fun i _ => abs_nonneg (A j i)).trans (hbound j)
  obtain ⟨ha, hb, hc⟩ := inverseRow_absSum_bounds A hA M hbound hM j pivot false hp
  simpa only [Bool.false_eq_true, ite_false, mul_right_comm] using
    ha.le.trans (hb.trans hc)

/-- The exact inverse norm is the row sum of its first maximal inverse row. -/
theorem inverseNorm_eq_of_firstAbsMax {d : ℕ} (data : RationalAffineData d) {j : Fin d}
    (hj : IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) j) :
    data.inverseNorm = ∑ k, |rationalMatrixInverse data.linear j k| :=
  rationalRowSumMax_eq_of_firstAbsMax _ hj

end CubeCovers
