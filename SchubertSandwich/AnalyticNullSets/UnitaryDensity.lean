import SchubertSandwich.AnalyticNullSets.RealSlice
import SchubertSandwich.AnalyticNullSets.UnitaryExpChart
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Complex polynomial density of the unitary group

Successive one-variable identity theorems extend vanishing along the real exponential
coordinates. The invertible derivative of that chart gives an open complex image, so an
entire function vanishing on the unitary group vanishes everywhere.
-/

namespace AnalyticNullSets

open Set Filter
open scoped Classical Topology Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- An entire function on matrix space vanishing on every unitary matrix vanishes everywhere. -/
theorem entire_zero_on_unitary {f : Matrix ι ι ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hunitary : ∀ A ∈ Matrix.unitaryGroup ι ℂ, f A = 0) : ∀ A, f A = 0 := by
  have hchart : AnalyticOnNhd ℂ (fun z => f (unitaryExpChart z)) univ := by
    intro z _
    exact (hf _ (mem_univ _)).comp (f := unitaryExpChart) (unitaryExpChart_analytic z)
  have hreal : ∀ r : ι × ι → ℝ, f (unitaryExpChart (fun ij => (r ij : ℂ))) = 0 :=
    fun r => hunitary _ (unitaryExpChart_real_mem r)
  have hzero := entire_zero_of_real_slice hchart hreal
  have hlocal : f =ᶠ[𝓝 (1 : Matrix ι ι ℂ)] 0 := by
    filter_upwards [unitaryExpChart_range_mem_nhds (ι := ι)] with A hA
    obtain ⟨z, rfl⟩ := hA
    exact hzero z
  have hident := hf.eq_of_eventuallyEq analyticOnNhd_const hlocal
  intro A
  exact congrFun hident A

/-- An entire function on two matrix factors vanishing on unitary pairs vanishes everywhere. -/
theorem entire_zero_on_unitary_pair {f : Matrix ι ι ℂ × Matrix ι ι ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ)
    (hunitary : ∀ A ∈ Matrix.unitaryGroup ι ℂ, ∀ B ∈ Matrix.unitaryGroup ι ℂ, f (A, B) = 0) :
    ∀ A B, f (A, B) = 0 := by
  have hfirst : ∀ B ∈ Matrix.unitaryGroup ι ℂ, ∀ A, f (A, B) = 0 := by
    intro B hB
    apply entire_zero_on_unitary
    · intro A _
      exact (hf (A, B) (mem_univ _)).comp
        (f := fun X : Matrix ι ι ℂ => (X, B)) (analyticAt_id.prod analyticAt_const)
    · intro A hA
      exact hunitary A hA B hB
  intro A
  apply entire_zero_on_unitary
  · intro B _
    exact (hf (A, B) (mem_univ _)).comp
      (f := fun X : Matrix ι ι ℂ => (A, X)) (analyticAt_const.prod analyticAt_id)
  · intro B hB
    exact hfirst B hB A

end AnalyticNullSets
