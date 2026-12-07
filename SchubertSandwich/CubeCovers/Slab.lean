import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Matrix.Mul

/-!
# Closed boxes cut by a slab

A row functional bounds an affine image in one direction. Intersecting that slab with a
coordinate box gives a closed outer set whose padding is controlled by the row's one-norm.
-/

open Matrix Metric Set
open scoped BigOperators

namespace CubeCovers

/-- The one-norm of a finite real row vector. -/
def rowOneNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, |v i|

/-- Row one-norms are nonnegative. -/
theorem rowOneNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ rowOneNorm v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- A row functional is bounded by its one-norm times the input sup norm. -/
theorem abs_dotProduct_le_rowOneNorm {ι : Type*} [Fintype ι] (v x : ι → ℝ) :
    |v ⬝ᵥ x| ≤ rowOneNorm v * ‖x‖ := by
  calc
    |∑ i, v i * x i| ≤ ∑ i, |v i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |v i| * |x i| := by simp only [abs_mul]
    _ ≤ ∑ i, |v i| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) (abs_nonneg _)
    _ = rowOneNorm v * ‖x‖ := by rw [rowOneNorm, Finset.sum_mul]

/-- Real one-norms of rational rows are the casts of their exact rational sums. -/
theorem rowOneNorm_ratCast {d : ℕ} (v : Fin d → ℚ) :
    rowOneNorm (fun i => (v i : ℝ)) = ((∑ i, |v i| : ℚ) : ℝ) := by
  simp only [rowOneNorm, Rat.cast_sum, Rat.cast_abs]

/-- Real support-row budgets agree with rational row multiplication and absolute sums. -/
theorem rowOneNorm_vecMul_ratCast {m n : ℕ} (v : Fin m → ℚ)
    (A : Matrix (Fin m) (Fin n) ℚ) :
    rowOneNorm ((fun i => (v i : ℝ)) ᵥ* A.map (algebraMap ℚ ℝ)) =
      ((∑ j, |(v ᵥ* A) j| : ℚ) : ℝ) := by
  have hcast (q : ℚ) : (algebraMap ℚ ℝ) q = (q : ℝ) := rfl
  simp only [rowOneNorm, Matrix.vecMul, dotProduct, Matrix.map_apply,
    Rat.cast_sum, Rat.cast_abs, Rat.cast_mul, hcast]

/-- A coordinate box centered at `f`, intersected with a slab of normal `v`. -/
def slabBox {d : ℕ} (f v : Fin d → ℝ) (R τ : ℝ) : Set (Fin d → ℝ) :=
  {t | ‖t - f‖ ≤ R ∧ |v ⬝ᵥ (t - f)| ≤ τ}

/-- Slab-box membership consists of a box inequality and a row-functional inequality. -/
@[simp] theorem mem_slabBox {d : ℕ} {f v t : Fin d → ℝ} {R τ : ℝ} :
    t ∈ slabBox f v R τ ↔ ‖t - f‖ ≤ R ∧ |v ⬝ᵥ (t - f)| ≤ τ := Iff.rfl

/-- A finite row functional is continuous. -/
theorem continuous_dotProduct_row {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun x : ι → ℝ => v ⬝ᵥ x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Slab boxes are closed. -/
theorem isClosed_slabBox {d : ℕ} (f v : Fin d → ℝ) (R τ : ℝ) :
    IsClosed (slabBox f v R τ) := by
  apply IsClosed.inter
  · exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  · exact isClosed_le
      ((continuous_dotProduct_row v).comp (continuous_id.sub continuous_const)).abs
      continuous_const

/-- An affine residual controls the image in the selected row direction. -/
theorem abs_dotProduct_sub_le_of_affine_error {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    {f t x : Fin d → ℝ} {r e : ℝ} (hx : ‖x‖ ≤ r)
    (herror : ‖t - f - A *ᵥ x‖ ≤ e) :
    |v ⬝ᵥ (t - f)| ≤ r * rowOneNorm (v ᵥ* A) + e * rowOneNorm v := by
  have hdecomp : t - f = A *ᵥ x + (t - f - A *ᵥ x) := by abel
  rw [hdecomp, dotProduct_add]
  calc
    |v ⬝ᵥ (A *ᵥ x) + v ⬝ᵥ (t - f - A *ᵥ x)| ≤
        |v ⬝ᵥ (A *ᵥ x)| + |v ⬝ᵥ (t - f - A *ᵥ x)| := abs_add_le _ _
    _ = |(v ᵥ* A) ⬝ᵥ x| + |v ⬝ᵥ (t - f - A *ᵥ x)| := by
      rw [dotProduct_mulVec]
    _ ≤ rowOneNorm (v ᵥ* A) * ‖x‖ + rowOneNorm v * ‖t - f - A *ᵥ x‖ :=
      add_le_add (abs_dotProduct_le_rowOneNorm _ _) (abs_dotProduct_le_rowOneNorm _ _)
    _ ≤ rowOneNorm (v ᵥ* A) * r + rowOneNorm v * e :=
      add_le_add (mul_le_mul_of_nonneg_left hx (rowOneNorm_nonneg _))
        (mul_le_mul_of_nonneg_left herror (rowOneNorm_nonneg _))
    _ = _ := by ring

/-- An affine residual and operator bound put the target in its box-slab enclosure. -/
theorem mem_slabBox_of_affine_error {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    {f t x : Fin d → ℝ} {r e M : ℝ} (hx : ‖x‖ ≤ r)
    (hA : ‖(Matrix.mulVecLin A).toContinuousLinearMap‖ ≤ M)
    (herror : ‖t - f - A *ᵥ x‖ ≤ e) :
    t ∈ slabBox f v (M * r + e)
      (r * rowOneNorm (v ᵥ* A) + e * rowOneNorm v) := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  constructor
  · have hdecomp : t - f = A *ᵥ x + (t - f - A *ᵥ x) := by abel
    rw [hdecomp]
    calc
      ‖A *ᵥ x + (t - f - A *ᵥ x)‖ ≤ ‖A *ᵥ x‖ + ‖t - f - A *ᵥ x‖ :=
        norm_add_le _ _
      _ ≤ ‖(Matrix.mulVecLin A).toContinuousLinearMap‖ * ‖x‖ + e :=
        add_le_add ((Matrix.mulVecLin A).toContinuousLinearMap.le_opNorm x) herror
      _ ≤ ‖(Matrix.mulVecLin A).toContinuousLinearMap‖ * r + e := by
        gcongr
      _ ≤ M * r + e := add_le_add (mul_le_mul_of_nonneg_right hA hr) (le_refl e)
  · exact abs_dotProduct_sub_le_of_affine_error A v hx herror

end CubeCovers
