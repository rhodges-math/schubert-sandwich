import SchubertSandwich.Encodings.Parse

/-!
# Unary list encodings

A natural number is written as a list of true symbols. Serializing three lists with this encoding
is injective, has length linear in the sum and number of entries, and admits polynomial-time access
to entries and list lengths.
-/

namespace Encodings

open Complexity

/-- A natural number in unary: `x` symbols `true`. -/
def unaryList (x : ℕ) : List Bool := List.replicate x true


/-! ### Reading the input -/


end Encodings
