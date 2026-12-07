import SchubertSandwich.Paper.ConditionalTargetCharts

/-! # The least expansion in the exceptional-value set -/

namespace Sandwich

open CompactIncidence ConditionalCounting Set Schubert.FinPermutation

private theorem nearSingular_iff_sInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} {τ : ℝ} (hne : (Metric.sphere (0 : E) 1).Nonempty) :
    NearSingular A τ ↔ sInf ((fun z => ‖A z‖) '' Metric.sphere 0 1) ≤ τ := by
  obtain ⟨v, hv, hmin, hiff⟩ := nearSingular_iff_le_minimum (A := A) (τ := τ) hne
  have hbdd : BddBelow ((fun z => ‖A z‖) '' Metric.sphere 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact norm_nonneg _
  have hinf : sInf ((fun z => ‖A z‖) '' Metric.sphere 0 1) = ‖A v‖ := by
    refine le_antisymm (csInf_le hbdd (mem_image_of_mem _ hv)) ?_
    apply le_csInf (hne.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact hmin hx
  rw [hinf]
  exact hiff

/-- The exceptional values are the boundary and least-expansion images of display (6.1). -/
theorem polarExceptionalValues_min_spec {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (τ : ℝ) :
    polarExceptionalValues u v w bal τ = {t | ∃ ω : PolarParameterSpace (schubertWords u v w),
      evIm u v w ω = t ∧ (ω ∉ polarParameterInterior (schubertWords u v w) ∨
        sInf ((fun z => ‖evImPolarDerivative u v w bal ω z‖) '' Metric.sphere 0 1) ≤ τ)} := by
  let E := EuclideanSpace ℝ (Fin (coordinateDimension n))
  have hd : 0 < coordinateDimension n := by
    unfold coordinateDimension
    have hpos : 0 < n := by omega
    positivity
  let basis := EuclideanSpace.basisFun (Fin (coordinateDimension n)) ℝ
  let j : Fin (coordinateDimension n) := ⟨0, hd⟩
  have hne : (Metric.sphere (0 : E) 1).Nonempty := by
    refine ⟨basis j, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact basis.norm_eq_one j
  rw [polarExceptionalValues_spec]
  ext t
  simp only [mem_ofPred_eq]
  apply exists_congr
  intro ω
  exact and_congr_right (fun _ => or_congr Iff.rfl
    (nearSingular_iff_sInf (A := evImPolarDerivative u v w bal ω) hne))

end Sandwich
