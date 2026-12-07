import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.Analytic.Polynomial

/-! # Null images from lower-dimensional complex coordinate spaces

Embed the source coordinates in the target coordinates and extend the map by ignoring
the remaining coordinates. Its real derivative has a nonzero dummy-coordinate kernel
vector, so equal-dimensional Sard gives a null image without an openness assumption.
-/

namespace AnalyticNullSets

open Set MeasureTheory
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real-differentiable map from fewer real or complex coordinates has a
null image of its domain. -/
theorem volume_image_of_card_lt {𝕜 : Type*} [RCLike 𝕜]
    [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume : Measure 𝕜)]
    {s : Set (ι → 𝕜)} {f : (ι → 𝕜) → κ → 𝕜}
    (hcard : Fintype.card ι < Fintype.card κ) (hf : DifferentiableOn ℝ f s) :
    volume (f '' s) = 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard.le
  have hnotSurjective : ¬ Function.Surjective e := by
    intro hsurjective
    exact (not_le_of_gt hcard) (Fintype.card_le_of_surjective e hsurjective)
  obtain ⟨j, hj⟩ := not_forall.mp hnotSurjective
  have hjne (i : ι) : e i ≠ j := fun heq => hj ⟨i, heq⟩
  let projection : (κ → 𝕜) →L[ℝ] (ι → 𝕜) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  let extendedSource : Set (κ → 𝕜) := projection ⁻¹' s
  let extendedMap : (κ → 𝕜) → κ → 𝕜 := f ∘ projection
  let derivative (z : κ → 𝕜) : (κ → 𝕜) →L[ℝ] (κ → 𝕜) :=
    (fderivWithin ℝ f s (projection z)).comp projection
  have hprojectionSingle : projection (Pi.single j (1 : 𝕜)) = 0 := by
    funext i
    change (Pi.single j (1 : 𝕜) : κ → 𝕜) (e i) = 0
    simp [hjne i]
  have hsingle : Pi.single j (1 : 𝕜) ≠ (0 : κ → 𝕜) := by
    intro hzero
    have hvalue := congrFun hzero j
    simp at hvalue
  have hdet (z : κ → 𝕜) : (derivative z).det = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hkernel
    have hinjective := LinearMap.ker_eq_bot.mp hkernel
    apply hsingle
    apply hinjective
    change (fderivWithin ℝ f s (projection z)) (projection (Pi.single j (1 : 𝕜))) =
      (fderivWithin ℝ f s (projection z)) (projection 0)
    simp only [hprojectionSingle, map_zero]
  have hnull : volume (extendedMap '' extendedSource) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := derivative)
    · intro z hz
      exact (hf (projection z) hz).hasFDerivWithinAt.comp z
        projection.hasFDerivAt.hasFDerivWithinAt (fun _ hx => hx)
    · intro z _
      exact hdet z
  apply measure_mono_null _ hnull
  rintro _ ⟨x, hx, rfl⟩
  let z : κ → 𝕜 := Function.extend e x 0
  have hprojection : projection z = x := by
    funext i
    exact e.injective.extend_apply x 0 i
  refine ⟨z, ?_, ?_⟩
  · change projection z ∈ s
    rw [hprojection]
    exact hx
  · change f (projection z) = f x
    rw [hprojection]

/-- The same lower-dimensional null-image result for complex-differentiable maps. -/
theorem volume_image_of_complex_card_lt {s : Set (ι → ℂ)} {f : (ι → ℂ) → κ → ℂ}
    (hcard : Fintype.card ι < Fintype.card κ) (hf : DifferentiableOn ℂ f s) :
    volume (f '' s) = 0 :=
  volume_image_of_card_lt hcard (hf.restrictScalars ℝ)

/-- Every polynomial map from fewer complex coordinates has a null image of any source set. -/
theorem volume_polynomial_image_of_card_lt (p : κ → MvPolynomial ι ℂ)
    (hcard : Fintype.card ι < Fintype.card κ) (s : Set (ι → ℂ)) :
    volume ((fun x k => MvPolynomial.aeval x (p k)) '' s) = 0 := by
  apply volume_image_of_complex_card_lt hcard
  intro x _
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  apply AnalyticAt.pi
  intro k
  exact AnalyticOnNhd.eval_continuousLinearMap
    (ContinuousLinearMap.id ℂ (ι → ℂ)) (p k) x (mem_univ x)

end AnalyticNullSets
