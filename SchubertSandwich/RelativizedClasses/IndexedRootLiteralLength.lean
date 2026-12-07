import SchubertSandwich.RelativizedClasses.IndexedRootApproximation
import Complexitylib.Classes.P.NatCodes
import Mathlib.Data.List.OfFn

/-! # Width of the signed integral coefficient stream -/

namespace RelativizedClasses

open Complexity

/-- The literal stream is the rectangular array of signed coefficients. -/
theorem RootApproximationData.literals_length (input : RootApproximationData) :
    input.literals.length = (input.degree + 1) * (input.coefficientBits + 1) := by
  unfold RootApproximationData.literals
  rw [List.length_flatten, List.map_ofFn]
  change (List.ofFn (fun i : Fin (input.degree + 1) =>
    (decide (input.coefficient i < 0) ::
      Nat.toBitsLE input.coefficientBits (input.coefficient i).natAbs).length)).sum = _
  simp only [List.length_cons, Nat.length_toBitsLE, List.ofFn_const, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id]

end RelativizedClasses
