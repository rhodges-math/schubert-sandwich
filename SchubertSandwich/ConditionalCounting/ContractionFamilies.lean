import SchubertSandwich.ConditionalCounting.NearSingular
import SchubertSandwich.CubeCovers.Contraction

/-! # An inverse bound at a regular point -/

noncomputable section

namespace ConditionalCounting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A positive lower expansion bound gives an inverse with reciprocal operator bound. -/
theorem exists_equiv_of_not_nearSingular [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} {η : ℝ} (hη : 0 < η) (h : ¬ NearSingular A η) :
    ∃ L : E ≃L[ℝ] E, L.toContinuousLinearMap = A ∧ ‖L.symm.toContinuousLinearMap‖ ≤ η⁻¹ := by
  have hi : Function.Injective A := by
    intro x y hxy
    by_contra hne
    have hv := lt_norm_apply_of_not_nearSingular h (sub_ne_zero.mpr hne)
    rw [map_sub, hxy, sub_self, norm_zero] at hv
    exact (mul_nonneg hη.le (norm_nonneg _)).not_gt hv
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap) rfl).mp hi
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨L, ContinuousLinearEquiv.coe_ofBijective _ _ _, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hη.le)
  intro y
  by_cases hy : y = 0
  · simp [hy]
  have hy' : L.symm y ≠ 0 := fun he => hy (L.symm.injective (he.trans L.symm.map_zero.symm))
  have hb := lt_norm_apply_of_not_nearSingular h hy'
  have he : A (L.symm y) = y := L.apply_symm_apply y
  rw [he] at hb
  change ‖L.symm y‖ ≤ η⁻¹ * ‖y‖
  rw [mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hη).mpr ((mul_comm _ _).trans_le hb.le)

end ConditionalCounting
