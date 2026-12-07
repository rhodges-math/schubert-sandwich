import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! # Bounds on the least singular value

A map is near singular at threshold `τ` if some unit vector is mapped to
norm at most `τ`. This is the least-singular-value criterion in Euclidean
coordinates. The formulation also gives closedness.
-/

namespace ConditionalCounting

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A unit-vector certificate that the least expansion of a linear map is at most `τ`. -/
def NearSingular (A : E →L[ℝ] E) (τ : ℝ) : Prop := ∃ v : E, ‖v‖ = 1 ∧ ‖A v‖ ≤ τ

/-- The least expansion criterion is equivalent to attainment of the minimum on the unit sphere. -/
theorem nearSingular_iff_le_minimum [FiniteDimensional ℝ E]
    {A : E →L[ℝ] E} {τ : ℝ} (hne : (Metric.sphere (0 : E) 1).Nonempty) :
    ∃ v ∈ Metric.sphere (0 : E) 1, IsMinOn (fun x => ‖A x‖) (Metric.sphere 0 1) v ∧
      (NearSingular A τ ↔ ‖A v‖ ≤ τ) := by
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
    A.continuous.norm.continuousOn
  refine ⟨v, hv, hmin, ?_⟩
  have hv' : ‖v‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hv
  constructor
  · rintro ⟨w, hw, hτ⟩
    exact (hmin (by simpa only [Metric.mem_sphere, dist_zero_right] using hw)).trans hτ
  · exact fun h => ⟨v, hv', h⟩

/-- A map whose least expansion is larger than `τ` expands each nonzero vector
by more than `τ` times that vector's norm. -/
theorem lt_norm_apply_of_not_nearSingular {A : E →L[ℝ] E} {τ : ℝ}
    (h : ¬ NearSingular A τ) {v : E} (hv : v ≠ 0) :
    τ * ‖v‖ < ‖A v‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hn.le]
    exact inv_mul_cancel₀ hn.ne'
  have hAu : τ < ‖A u‖ := lt_of_not_ge fun hτ => h ⟨u, hu, hτ⟩
  have he : ‖A u‖ = ‖A v‖ / ‖v‖ := by
    simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hn.le]
    rw [div_eq_mul_inv, mul_comm]
  rw [he] at hAu
  exact (lt_div_iff₀ hn).mp hAu

/-- In a compact source set, the near-singular points of a continuous family of
linear maps form a compact subset. -/
theorem isCompact_nearSingular [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) {A : X → E →L[ℝ] E} (hA : Continuous A) (τ : ℝ) :
    IsCompact {x ∈ s | NearSingular (A x) τ} := by
  let P : Set (X × E) := (s ×ˢ Metric.sphere 0 1) ∩ {p | ‖A p.1 p.2‖ ≤ τ}
  have hclosed : IsClosed {p : X × E | ‖A p.1 p.2‖ ≤ τ} :=
    isClosed_le ((hA.comp continuous_fst).clm_apply continuous_snd).norm continuous_const
  have hPc : IsCompact P := (hs.prod (isCompact_sphere _ _)).inter_right hclosed
  have he : Prod.fst '' P = {x ∈ s | NearSingular (A x) τ} := by
    ext x
    constructor
    · rintro ⟨⟨y, v⟩, ⟨⟨hy, hv⟩, hbound⟩, rfl⟩
      exact ⟨hy, v, by simpa only [Metric.mem_sphere, dist_zero_right] using hv, hbound⟩
    · rintro ⟨hx, v, hv, hbound⟩
      exact ⟨(x, v), ⟨⟨hx, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩,
        hbound⟩, rfl⟩
  exact he ▸ hPc.image continuous_fst

end ConditionalCounting
