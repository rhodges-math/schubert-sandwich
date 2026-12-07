import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Entire-function uniqueness on the real coordinate slice

Successive one-variable identity theorems extend vanishing from real coordinates to all
complex coordinates in any finite coordinate space.
-/

namespace AnalyticNullSets

open Set Filter
open scoped Classical Topology

/-- An entire function of one complex variable vanishing on the real axis vanishes everywhere. -/
theorem entire_zero_of_real_axis {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hreal : ∀ r : ℝ, f r = 0) : ∀ z, f z = 0 := by
  let seq : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1)
  have hseq : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall ?_⟩
    intro n
    change 1 / ((n : ℂ) + 1) ≠ 0
    exact one_div_ne_zero (by exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity))
  have hzero : ∀ n, f (seq n) = 0 := by
    intro n
    have h := hreal (1 / ((n : ℝ) + 1))
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add,
      Complex.ofReal_natCast] using h
  have hfrequent : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    by_contra hnot
    obtain ⟨n, hn⟩ := (hseq.eventually (not_frequently.mp hnot)).exists
    exact hn (hzero n)
  have hident := hf.eq_of_frequently_eq analyticOnNhd_const hfrequent
  intro z
  exact congrFun hident z

/-- An entire function on finite complex coordinates is determined by its real coordinate slice. -/
theorem entire_zero_of_real_slice {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (hreal : ∀ r : ι → ℝ, f (fun i => (r i : ℂ)) = 0) :
    ∀ z, f z = 0 := by
  have hfinite : ∀ s : Finset ι, ∀ z : ι → ℂ, (∀ i, i ∉ s → (z i).im = 0) → f z = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      have heq : (fun i => ((z i).re : ℂ)) = z := by
        funext i
        apply Complex.ext
        · rfl
        · simpa using (hz i (by simp)).symm
      rw [← heq]
      exact hreal (fun i => (z i).re)
    | @insert i s hi ih =>
      intro z hz
      let coordinate : ℂ → (ι → ℂ) := fun w => z + Pi.single i (w - z i)
      have hcoordinate : ∀ w, AnalyticAt ℂ coordinate w := by
        intro w
        have hsub : AnalyticAt ℂ (fun t : ℂ => t - z i) w :=
          analyticAt_id.fun_sub analyticAt_const
        exact analyticAt_const.fun_add
          (((ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) i).analyticAt (w - z i)).comp
            (f := fun t : ℂ => t - z i) hsub)
      have hanalytic : AnalyticOnNhd ℂ (fun w => f (coordinate w)) univ :=
        fun w _ => (hf _ (mem_univ _)).comp (hcoordinate w)
      have haxis : ∀ r : ℝ, f (coordinate r) = 0 := by
        intro r
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          simp [coordinate]
        · have hjinsert : j ∉ insert i s := by simp [hji, hj]
          simpa [coordinate, Pi.single_eq_of_ne hji] using hz j hjinsert
      have hident := entire_zero_of_real_axis hanalytic haxis
      simpa [coordinate] using hident (z i)
  intro z
  exact hfinite Finset.univ z (fun i hi => (hi (Finset.mem_univ i)).elim)

end AnalyticNullSets
