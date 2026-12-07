import SchubertSandwich.ConditionalCounting.AxisCube
import SchubertSandwich.Paper.Parameters

/-! # Radial boundary of the lifted source cube -/

namespace Sandwich

open ConditionalCounting Set

/-- Every radial face of the lifted closed source cube. -/
def conditionalRadialBoundary (n : ℕ) : Set (Fin (coordinateDimension n) → ℝ) :=
  {x ∈ axisCube (fun _ => 0) 1 | ∃ i, i.val < n * (n - 1) ∧ (x i = 0 ∨ x i = 1)}

end Sandwich
