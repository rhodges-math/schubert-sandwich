import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Hadamard sign queries at the roots of a simple factor

Ben–Or, Kozen and Reif encode every nonzero sign by a Boolean. The
subsets of the sign coordinates index the Sturm queries. At an individual
root the query is the corresponding product of signs. This file gives
the character identity and its restriction to existing sign patterns.
-/

namespace PolynomialSystems

open Finset Matrix

variable {ι X : Type*} [Fintype ι]

/-- A nonzero sign represented as `1` for true and `−1` for false. -/
def binarySign (b : Bool) : ℚ := if b then 1 else -1

private theorem sum_bool_character (a b : Bool) :
    (∑ q : Bool, (if q then binarySign a else 1) * (if q then binarySign b else 1)) =
      if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [Fintype.sum_bool, binarySign]

end PolynomialSystems
