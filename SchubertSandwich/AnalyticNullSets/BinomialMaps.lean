import SchubertSandwich.AnalyticNullSets.BinomialStar
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Algebra maps of binomial series

A continuous algebra map transports the convergent binomial power series term by term.
In particular this applies to the concrete unitary conjugations used in diagonalization.
-/

namespace AnalyticNullSets

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E]
  [NormedRing F] [NormedAlgebra 𝕜 F]

/-- A continuous algebra map transports the convergent binomial power series. -/
theorem map_binomialPower (f : E →ₐ[𝕜] F) (hf : Continuous f) (a : 𝕜)
    {x : E} (hx : ‖x‖ < 1) : f (binomialPower a x) = binomialPower a (f x) := by
  let T : E →L[𝕜] F := { f.toLinearMap with cont := hf }
  have hsum := T.map_tsum (binomialPower_summable_norm a hx).of_norm
  rw [binomialPower_eq_tsum, binomialPower_eq_tsum]
  change T (∑' n, Ring.choose a n • x ^ n) = _
  rw [hsum]
  apply tsum_congr
  intro n
  change f (Ring.choose a n • x ^ n) = Ring.choose a n • f x ^ n
  rw [map_smul, map_pow]

/-- A continuous algebra map transports the convergent binomial square root. -/
theorem map_binomialSqrt (f : E →ₐ[𝕜] F) (hf : Continuous f) {x : E} (hx : ‖x‖ < 1) :
    f (binomialSqrt (𝕜 := 𝕜) x) = binomialSqrt (𝕜 := 𝕜) (f x) := by
  unfold binomialSqrt
  rw [map_binomialPower f hf (1 / 2 : 𝕜) (by simpa using hx : ‖-x‖ < 1), map_neg]

end AnalyticNullSets
