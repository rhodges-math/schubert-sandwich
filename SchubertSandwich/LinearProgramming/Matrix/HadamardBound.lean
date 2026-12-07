import Mathlib.Analysis.InnerProductSpace.Orientation

/-! # Determinant and minor bounds from Hadamard's inequality -/

namespace LinearProgramming

open Matrix
open scoped BigOperators

/-- Hadamard's inequality for the Euclidean norms of the columns of a real matrix. -/
theorem abs_det_le_prod_column_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ j : Fin n, ‖WithLp.toLp 2 fun i : Fin n => A i j‖ := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨finrank_euclideanSpace_fin⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => A i j
  have hv := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b, Module.Basis.det_apply] at hv
  have hA : b.toBasis.toMatrix v = A := by
    ext i j
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  rwa [hA] at hv

/-- Bounded integer entries give a power bound on the determinant. -/
theorem abs_int_det_le_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (U : ℤ)
    (hU : 0 ≤ U) (hA : ∀ i j, |A i j| ≤ U) :
    |A.det| ≤ ((n : ℤ) * U) ^ n := by
  let M : Matrix (Fin n) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
  have hM : M.det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have hV (j : Fin n) : ‖WithLp.toLp 2 fun i : Fin n => M i j‖ ≤ (n : ℝ) * (U : ℝ) := by
    have hn : (0 : ℝ) ≤ n := by positivity
    have hu : (0 : ℝ) ≤ U := by exact_mod_cast hU
    have hb (i : Fin n) : ‖M i j‖ ^ 2 ≤ (U : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      change |(A i j : ℝ)| ≤ (U : ℝ)
      exact_mod_cast hA i j
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_iff.mpr ⟨mul_nonneg hn hu, ?_⟩)
    change ∑ i : Fin n, ‖M i j‖ ^ 2 ≤ _
    calc
      _ ≤ ∑ _i : Fin n, (U : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hb i
      _ = (n : ℝ) * (U : ℝ) ^ 2 := by simp
      _ ≤ ((n : ℝ) * (U : ℝ)) ^ 2 := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show n ≤ n ^ 2 by rw [pow_two]; exact Nat.le_mul_self n)
  have hr : |M.det| ≤ ((n : ℝ) * (U : ℝ)) ^ n := by
    refine (abs_det_le_prod_column_norm M).trans ?_
    calc
      _ ≤ ∏ _j : Fin n, (n : ℝ) * (U : ℝ) := by
        gcongr with j
        exact hV j
      _ = _ := by simp
  rw [hM] at hr
  exact_mod_cast hr

end LinearProgramming
