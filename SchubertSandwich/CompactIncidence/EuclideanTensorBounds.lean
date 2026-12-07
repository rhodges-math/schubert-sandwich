import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean tensor norms bound operator norms

Contracting a finite coordinate tensor along one Euclidean direction costs at
most the norm of that direction. Applying the same estimate for a second
direction gives the bilinear operator bound.
-/

noncomputable section

namespace CompactIncidence

private theorem euclidean_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl (fun i _ => sq_abs (x i))

/-- The Euclidean norm of a single contraction is bounded by the tensor and direction norms. -/
theorem euclidean_tensor_contract {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι × κ → ℝ) (a : ι → ℝ) :
    ‖WithLp.toLp 2 (fun k => ∑ i, a i * E (i, k))‖ ≤
      ‖WithLp.toLp 2 E‖ * ‖WithLp.toLp 2 a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, euclidean_sq, euclidean_sq, euclidean_sq]
  calc
    (∑ k, (∑ i, a i * E (i, k)) ^ 2) ≤
        ∑ k, (∑ i, a i ^ 2) * (∑ i, E (i, k) ^ 2) :=
      Finset.sum_le_sum (fun k _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    _ = (∑ i, a i ^ 2) * (∑ k, ∑ i, E (i, k) ^ 2) := (Finset.mul_sum ..).symm
    _ = _ := by
      have hsum : (∑ k, ∑ i, E (i, k) ^ 2) = ∑ q : ι × κ, E q ^ 2 := by
        rw [Finset.sum_comm]
        exact (Fintype.sum_prod_type (fun q : ι × κ => E q ^ 2)).symm
      rw [hsum, mul_comm]

/-- The Euclidean norm of a second contraction bounds the bilinear map in any directions. -/
theorem euclidean_tensor_contract₂ {ι κ ξ : Type*} [Fintype ι] [Fintype κ] [Fintype ξ]
    (E : ι × κ × ξ → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    ‖WithLp.toLp 2 (fun k => ∑ j, b j * (∑ i, a i * E (i, j, k)))‖ ≤
      ‖WithLp.toLp 2 E‖ * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  have h := euclidean_tensor_contract (fun jk : κ × ξ => ∑ i, a i * E (i, jk)) b
  apply h.trans
  exact mul_le_mul_of_nonneg_right (euclidean_tensor_contract E a) (norm_nonneg _)

/-- A scalar-valued contraction is the Cauchy–Schwarz inequality in coordinates. -/
theorem euclidean_scalar_contract {ι : Type*} [Fintype ι] (E a : ι → ℝ) :
    |∑ i, a i * E i| ≤ ‖WithLp.toLp 2 E‖ * ‖WithLp.toLp 2 a‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs, mul_pow, euclidean_sq, euclidean_sq, mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- Contracting a scalar-valued bilinear tensor twice gives the two-direction bound. -/
theorem euclidean_scalar_contract₂ {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι × κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    |∑ j, b j * (∑ i, a i * E (i, j))| ≤
      ‖WithLp.toLp 2 E‖ * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ :=
  (euclidean_scalar_contract _ b).trans
    (mul_le_mul_of_nonneg_right (euclidean_tensor_contract E a) (norm_nonneg _))

end CompactIncidence
