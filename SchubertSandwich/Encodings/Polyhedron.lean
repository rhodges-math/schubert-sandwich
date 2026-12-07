import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite integer linear systems

A system records its number of variables and a list of dense integer rows. Missing coefficients
are zero and coefficients past the dimension are ignored.
-/

namespace Encodings

/-- A finite system of linear inequalities `a · x ≤ β` with integer coefficients in `dim`
variables. A row is a dense coefficient list `a` (missing entries are `0`, entries beyond `dim` are
ignored) together with its right-hand side `β`. -/
structure IntPolyhedron where
  /-- The number of variables. -/
  dim : ℕ
  /-- The rows `(a, β)` of the inequalities `a · x ≤ β`. -/
  rows : List (List ℤ × ℤ)

namespace IntPolyhedron

variable (P : IntPolyhedron) {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


end IntPolyhedron

end Encodings
