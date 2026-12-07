import SchubertSandwich.ConditionalCounting.ContractionFamilies
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Left and right least-expansion bounds of square operators -/

namespace ConditionalCounting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A unit-vector certificate of a small right expansion gives a unit
certificate for the adjoint with the same bound. -/
theorem NearSingular.adjoint {A : E →L[ℝ] E} {τ : ℝ} (h : NearSingular A τ) :
    NearSingular A.adjoint τ := by
  obtain ⟨u, hu, hAu⟩ := h
  by_contra hbad
  have hS : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨u, by simpa only [Metric.mem_sphere, dist_zero_right] using hu⟩
  obtain ⟨v, _, hmin, he⟩ :=
    nearSingular_iff_le_minimum (A := A.adjoint) (τ := τ) hS
  have hgt : τ < ‖A.adjoint v‖ := lt_of_not_ge (fun hv => hbad (he.mpr hv))
  let η := (τ + ‖A.adjoint v‖) / 2
  have hτη : τ < η := by dsimp [η]; linarith
  have hη : 0 < η := ((norm_nonneg _).trans hAu).trans_lt hτη
  have hηmin : η < ‖A.adjoint v‖ := by dsimp [η]; linarith
  have hleft : ¬ NearSingular A.adjoint η := by
    rintro ⟨w, hw, hAw⟩
    have hwS : w ∈ Metric.sphere (0 : E) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hw
    exact hηmin.not_ge ((hmin hwS).trans hAw)
  obtain ⟨L, hL, hbound⟩ := exists_equiv_of_not_nearSingular hη hleft
  let B := L.symm.toContinuousLinearMap
  have hcomp : A.adjoint.comp B = ContinuousLinearMap.id ℝ E := by
    ext x
    change A.adjoint (L.symm x) = x
    rw [← hL]
    exact L.apply_symm_apply x
  have hr := congrArg (fun T : E →L[ℝ] E => T.adjoint) hcomp
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_id] at hr
  have hu' : B.adjoint (A u) = u := DFunLike.congr_fun hr u
  have hB : ‖B.adjoint‖ ≤ η⁻¹ := by
    simpa only [LinearIsometryEquiv.norm_map] using hbound
  have hnorm := B.adjoint.le_opNorm (A u)
  rw [hu', hu] at hnorm
  have hle : 1 ≤ η⁻¹ * τ := hnorm.trans
    (mul_le_mul hB hAu (norm_nonneg _) (inv_nonneg.mpr hη.le))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hη, one_mul] at hle
  exact hτη.not_ge hle

end ConditionalCounting
