import SchubertSandwich.AnalyticNullSets.Boxes
import Mathlib.Topology.Order.Basic

/-! # Null zero sets on connected open sets

A nonzero real-analytic function on a connected open subset of a finite real coordinate
space has a Lebesgue-null zero set. The proof combines dimension induction on closed boxes
with the analytic identity theorem and local nullity.

## References

B. S. Mityagin, *The zero set of a real analytic function*, Mathematical Notes 107
(2020), 529–530, Proposition 0.
-/

namespace AnalyticNullSets

open Set Filter Metric MeasureTheory
open scoped Topology

/-- A closed supremum-norm ball is a closed coordinate box. -/
theorem closedBall_eq_box {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    closedBall x r = Icc (fun i => x i - r) (fun i => x i + r) := by
  rw [closedBall_pi x hr]
  simp_rw [Real.closedBall_eq_Icc]
  exact Set.pi_univ_Icc _ _

/-- A nonzero analytic function on a preconnected set is nonzero in each of its neighborhoods. -/
theorem exists_ne_zero_in_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s neighborhood : Set E} {x : E} (hf : AnalyticOnNhd ℝ f s)
    (hconnected : IsPreconnected s) (hx : x ∈ s)
    (hnonzero : ∃ y ∈ s, f y ≠ 0) (hneighborhood : neighborhood ∈ 𝓝 x) :
    ∃ y ∈ neighborhood, f y ≠ 0 := by
  classical
  by_contra h
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hneighborhood] with y hy
    by_contra hvalue
    exact h ⟨y, hy, hvalue⟩
  have hident := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconnected hx hzero
  obtain ⟨y, hy, hvalue⟩ := hnonzero
  exact hvalue (hident hy)

/-- A nonzero analytic function on a connected open set has a Lebesgue-null zero set. -/
theorem volume_zeroSet_of_isOpen {n : ℕ} {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hf : AnalyticOnNhd ℝ f s) (hopen : IsOpen s) (hconnected : IsPreconnected s)
    (hnonzero : ∃ y ∈ s, f y ≠ 0) : volume {x | x ∈ s ∧ f x = 0} = 0 := by
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp hopen x hx.1
  have hr : 0 < ε / 2 := half_pos hε
  have hsubset : closedBall x (ε / 2) ⊆ s :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεs
  have hballnhds : closedBall x (ε / 2) ∈ 𝓝 x := closedBall_mem_nhds x hr
  have hballnonzero := exists_ne_zero_in_nhds hf hconnected hx.1 hnonzero hballnhds
  have hballnull : volume {y | y ∈ closedBall x (ε / 2) ∧ f y = 0} = 0 := by
    rw [closedBall_eq_box x hr.le] at hsubset hballnonzero ⊢
    exact volume_zeroSet_Icc n (hf.mono hsubset) hballnonzero
  refine ⟨{y | y ∈ s ∧ f y = 0} ∩ closedBall x (ε / 2), ?_, ?_⟩
  · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hballnhds)
  · refine measure_mono_null ?_ hballnull
    intro y hy
    exact ⟨hy.2, hy.1.2⟩

end AnalyticNullSets
