import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Affine enclosures and interior cores

An affine image of a closed ball, enlarged by a closed error ball, gives a compact outer
enclosure. An invertible affine map also determines an open interior core.

## Implementation notes

On a finite product of copies of `ℝ`, closed balls are cubes for the supremum norm.
-/

namespace CubeCovers

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The open affine core with a margin determined by the inverse norm. -/
def innerSet (f : F) (A : E ≃L[ℝ] F) (r e : ℝ) : Set F :=
  {t | ‖A.symm (t - f)‖ < r - 2 * ‖A.symm.toContinuousLinearMap‖ * e}

/-- Membership in the interior core is a strict bound on the affine inverse. -/
theorem mem_innerSet_iff {f t : F} {A : E ≃L[ℝ] F} {r e : ℝ} :
    t ∈ innerSet f A r e ↔
      ‖A.symm (t - f)‖ < r - 2 * ‖A.symm.toContinuousLinearMap‖ * e :=
  Iff.rfl

/-- The affine interior core is open. -/
theorem isOpen_innerSet (f : F) (A : E ≃L[ℝ] F) (r e : ℝ) :
    IsOpen (innerSet f A r e) :=
  isOpen_lt (A.symm.continuous.comp (continuous_id.sub continuous_const)).norm
    continuous_const

end CubeCovers
