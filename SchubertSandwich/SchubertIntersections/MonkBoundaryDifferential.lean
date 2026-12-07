import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Invertible boundary differential with a free pencil parameter -/

namespace SchubertIntersections

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An invertible tangential differential and a nonzero normal coefficient give an invertible
block-triangular differential, even with terms in the free parameter. -/
noncomputable def monkBoundaryDifferential (A : E ≃L[𝕜] F) (v w : F) (δ ε : 𝕜) (hδ : δ ≠ 0) :
    ((E × 𝕜) × 𝕜) ≃L[𝕜] ((F × 𝕜) × 𝕜) where
  toLinearEquiv :=
    { toFun := fun z => ((A z.1.1 + z.1.2 • v + z.2 • w, δ * z.1.2 + ε * z.2), z.2)
      invFun := fun z =>
        let t := δ⁻¹ * (z.1.2 - ε * z.2)
        ((A.symm (z.1.1 - t • v - z.2 • w), t), z.2)
      left_inv := by
        rintro ⟨⟨x, t⟩, s⟩
        have ht : δ⁻¹ * (δ * t + ε * s - ε * s) = t := by
          rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
        change ((A.symm (A x + t • v + s • w -
          (δ⁻¹ * (δ * t + ε * s - ε * s)) • v - s • w),
          δ⁻¹ * (δ * t + ε * s - ε * s)), s) = ((x, t), s)
        rw [ht, show A x + t • v + s • w - t • v - s • w = A x by abel, A.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨y, r⟩, s⟩
        let t := δ⁻¹ * (r - ε * s)
        have hr : δ * t + ε * s = r := by
          rw [show t = δ⁻¹ * (r - ε * s) from rfl, ← mul_assoc,
            mul_inv_cancel₀ hδ, one_mul, sub_add_cancel]
        change ((A (A.symm (y - t • v - s • w)) + t • v + s • w, δ * t + ε * s), s) =
          ((y, r), s)
        rw [hr, A.apply_symm_apply, show y - t • v - s • w + t • v + s • w = y by abel]
      map_add' := by
        rintro ⟨⟨x, t⟩, s⟩ ⟨⟨x', t'⟩, s'⟩
        apply Prod.ext
        · apply Prod.ext
          · change A (x + x') + (t + t') • v + (s + s') • w =
              (A x + t • v + s • w) + (A x' + t' • v + s' • w)
            rw [map_add, add_smul, add_smul]
            abel
          · change δ * (t + t') + ε * (s + s') = (δ * t + ε * s) + (δ * t' + ε * s')
            ring
        · rfl
      map_smul' := by
        rintro c ⟨⟨x, t⟩, s⟩
        apply Prod.ext
        · apply Prod.ext
          · change A (c • x) + (c * t) • v + (c * s) • w = c • (A x + t • v + s • w)
            simp only [map_smul, smul_add, mul_smul]
          · change δ * (c * t) + ε * (c * s) = c * (δ * t + ε * s)
            ring
        · rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The augmented differential has the prescribed tangential, normal and parameter blocks. -/
theorem monkBoundaryDifferential_apply (A : E ≃L[𝕜] F) (v w : F) (δ ε : 𝕜) (hδ : δ ≠ 0)
    (x : E) (t s : 𝕜) :
    monkBoundaryDifferential A v w δ ε hδ ((x, t), s) =
      ((A x + t • v + s • w, δ * t + ε * s), s) := rfl

end SchubertIntersections
