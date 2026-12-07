import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.BoundedUnaryAddress

/-! # Unary depth and workspace for compact schedule directories -/

namespace RelativizedClasses

open Complexity

/-- The compact depth field has a unary implementation when a
time-constructible clock bounds it. -/
theorem LayerDirectory.depth_unary_of_bound {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {clock : List Bool → ℕ} (hclock : UnaryFn clock) (hBound : ∀ x, (S x).depth ≤ clock x) :
    UnaryFn (fun x => (S x).depth) :=
  (DirectoryNat.minUnary hclock hS.depth).of_eq fun x => min_eq_right (hBound x)

end RelativizedClasses
