import SchubertSandwich.AnalyticNullSets.Open
import Mathlib.Analysis.Complex.Basic

/-! # Complex-valued real-analytic zero sets

Nullity of scalar real-analytic zero sets applies to complex-valued functions by taking a
real or imaginary component with a nonzero value.
-/

namespace AnalyticNullSets

open MeasureTheory

/-- A nonzero complex-valued real-analytic function on a connected open set has null zeros. -/
theorem volume_complex_zeroSet {n : ℕ} {f : (Fin n → ℝ) → ℂ} {s : Set (Fin n → ℝ)}
    (hf : AnalyticOnNhd ℝ f s) (hopen : IsOpen s) (hconnected : IsPreconnected s)
    (hnonzero : ∃ x ∈ s, f x ≠ 0) : volume {x | x ∈ s ∧ f x = 0} = 0 := by
  obtain ⟨x₀, hx₀, hvalue⟩ := hnonzero
  by_cases hre : (f x₀).re = 0
  · have him : (f x₀).im ≠ 0 := by
      intro him
      exact hvalue (Complex.ext hre him)
    have hcomponent : AnalyticOnNhd ℝ (fun x => (f x).im) s :=
      fun x hx => (Complex.imCLM.analyticAt _).comp (hf x hx)
    have hnull := volume_zeroSet_of_isOpen hcomponent hopen hconnected ⟨x₀, hx₀, him⟩
    refine measure_mono_null ?_ hnull
    intro x hx
    exact ⟨hx.1, by rw [hx.2, Complex.zero_im]⟩
  · have hcomponent : AnalyticOnNhd ℝ (fun x => (f x).re) s :=
      fun x hx => (Complex.reCLM.analyticAt _).comp (hf x hx)
    have hnull := volume_zeroSet_of_isOpen hcomponent hopen hconnected ⟨x₀, hx₀, hre⟩
    refine measure_mono_null ?_ hnull
    intro x hx
    exact ⟨hx.1, by rw [hx.2, Complex.zero_re]⟩

end AnalyticNullSets
