import SchubertSandwich.CubeCovers.Affine

/-!
# Closed outer boxes in inverse coordinates

An affine error of norm at most `e` enlarges the inverse-coordinate radius by
`‖A.symm‖ * e`. These boxes have closed membership and admit padding by a target ball.
-/

open Metric Set

namespace CubeCovers

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed affine box with an inverse-coordinate allowance for target error. -/
def inverseBox (f : F) (A : E ≃L[ℝ] F) (r e : ℝ) : Set F :=
  {t | ‖A.symm (t - f)‖ ≤ r + ‖A.symm.toContinuousLinearMap‖ * e}

/-- Membership in an inverse box is one non-strict norm comparison. -/
@[simp] theorem mem_inverseBox {f t : F} {A : E ≃L[ℝ] F} {r e : ℝ} :
    t ∈ inverseBox f A r e ↔
      ‖A.symm (t - f)‖ ≤ r + ‖A.symm.toContinuousLinearMap‖ * e := Iff.rfl

/-- Inverse boxes are closed, including when the allowed radius is negative. -/
theorem isClosed_inverseBox (f : F) (A : E ≃L[ℝ] F) (r e : ℝ) :
    IsClosed (inverseBox f A r e) :=
  isClosed_le (A.symm.continuous.comp (continuous_id.sub continuous_const)).norm
    continuous_const

/-- A bounded source displacement and affine residual give inverse-box membership. -/
theorem mem_inverseBox_of_affine_error {f t : F} {A : E ≃L[ℝ] F}
    {v : E} {r e : ℝ} (hv : ‖v‖ ≤ r) (herror : ‖t - f - A v‖ ≤ e) :
    t ∈ inverseBox f A r e := by
  have hdecomp : A.symm (t - f) = v + A.symm (t - f - A v) := by
    simp only [map_sub, A.symm_apply_apply]
    abel
  rw [mem_inverseBox, hdecomp]
  calc
    ‖v + A.symm (t - f - A v)‖ ≤ ‖v‖ + ‖A.symm (t - f - A v)‖ := norm_add_le _ _
    _ ≤ r + ‖A.symm.toContinuousLinearMap‖ * e := by
      exact add_le_add hv ((A.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left herror (norm_nonneg _)))

/-- Increasing the target error enlarges an inverse box. -/
theorem inverseBox_mono_error {f : F} {A : E ≃L[ℝ] F} {r e e' : ℝ}
    (hee' : e ≤ e') : inverseBox f A r e ⊆ inverseBox f A r e' := by
  intro t ht
  exact (mem_inverseBox.mp ht).trans (add_le_add (le_refl r)
    (mul_le_mul_of_nonneg_left hee' (norm_nonneg _)))

/-- The strict contraction core lies in the closed inverse box for nonnegative error. -/
theorem innerSet_subset_inverseBox {f : F} {A : E ≃L[ℝ] F} {r e : ℝ}
    (he : 0 ≤ e) : innerSet f A r e ⊆ inverseBox f A r e := by
  intro t ht
  have ha : 0 ≤ ‖A.symm.toContinuousLinearMap‖ * e := mul_nonneg (norm_nonneg _) he
  have ht' := (mem_innerSet_iff.mp ht)
  exact ht'.le.trans (by linarith)

/-- An inverse-box point has the forward displacement bounded by its source radius. -/
theorem norm_sub_le_of_mem_inverseBox {f t : F} {A : E ≃L[ℝ] F} {r e : ℝ}
    (ht : t ∈ inverseBox f A r e) :
    ‖t - f‖ ≤ ‖A.toContinuousLinearMap‖ *
      (r + ‖A.symm.toContinuousLinearMap‖ * e) := by
  calc
    ‖t - f‖ = ‖A (A.symm (t - f))‖ := by rw [A.apply_symm_apply]
    _ ≤ ‖A.toContinuousLinearMap‖ * ‖A.symm (t - f)‖ :=
      A.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (norm_nonneg _)

end CubeCovers
