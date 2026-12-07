import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic

/-! # Axis-parallel cubes -/

namespace ConditionalCounting

open Set

/-- An axis-parallel cube with a prescribed lower corner and side. -/
def axisCube {ι : Type*} (lower : ι → ℝ) (ρ : ℝ) : Set (ι → ℝ) :=
  Set.pi univ fun i => Icc (lower i) (lower i + ρ)

end ConditionalCounting
