import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Persistence of zeros under a parameter

An invertible derivative of the map recording a parameter and a residual produces
nearby zeros at all sufficiently small parameter values. This is the local implicit
function construction by inversion of the parameter-residual map.
-/

namespace PolynomialSystems

open Filter
open scoped Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- An invertible parameter-residual derivative makes a zero persist in every neighborhood. -/
theorem eventually_exists_zero {family : 𝕜 → E → E} {x₀ : E}
    {derivative : (𝕜 × E) ≃L[𝕜] (𝕜 × E)}
    (hderivative : HasStrictFDerivAt (fun p : 𝕜 × E => (p.1, family p.1 p.2))
      derivative.toContinuousLinearMap (0, x₀))
    (hzero : family 0 x₀ = 0) {neighborhood : Set E} (hneighborhood : neighborhood ∈ 𝓝 x₀) :
    ∀ᶠ ε in 𝓝 (0 : 𝕜), ∃ x ∈ neighborhood, family ε x = 0 := by
  let map : 𝕜 × E → 𝕜 × E := fun p => (p.1, family p.1 p.2)
  let inverse := hderivative.localInverse map derivative (0, x₀)
  have hparameter : Tendsto (fun ε : 𝕜 => (ε, (0 : E))) (𝓝 0) (𝓝 (map (0, x₀))) := by
    simpa only [map, hzero, id_eq] using
      (continuousAt_id.prodMk continuousAt_const :
        ContinuousAt (fun ε : 𝕜 => (ε, (0 : E))) 0).tendsto
  have hright : ∀ᶠ ε in 𝓝 (0 : 𝕜), map (inverse (ε, 0)) = (ε, 0) :=
    hparameter.eventually hderivative.eventually_right_inverse
  have hinverse : Tendsto (fun ε : 𝕜 => inverse (ε, 0)) (𝓝 0) (𝓝 (0, x₀)) :=
    hderivative.localInverse_tendsto.comp hparameter
  have hnear : ∀ᶠ ε in 𝓝 (0 : 𝕜), (inverse (ε, 0)).2 ∈ neighborhood :=
    ((continuous_snd.tendsto (0, x₀)).comp hinverse).eventually hneighborhood
  filter_upwards [hright, hnear] with ε hε hlocal
  refine ⟨(inverse (ε, 0)).2, hlocal, ?_⟩
  have hfirst : (inverse (ε, 0)).1 = ε := congrArg Prod.fst hε
  have hresidual : family (inverse (ε, 0)).1 (inverse (ε, 0)).2 = 0 :=
    congrArg Prod.snd hε
  rwa [hfirst] at hresidual

end PolynomialSystems
