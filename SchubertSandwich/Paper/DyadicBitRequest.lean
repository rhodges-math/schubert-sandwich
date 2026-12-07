import Mathlib.Data.Nat.Bitwise

/-! # Bit requests for dyadic numbers in the indexed endpoint computation -/

namespace Sandwich

/-- A request selects the sign or a binary place value indexed by an integer. -/
inductive DyadicBitRequest
  | sign
  | digit (position : ℤ)

/-- Encode the request tag, then the sign and binary magnitude of the position. -/
def DyadicBitRequest.code : DyadicBitRequest → List Bool
  | .sign => [false]
  | .digit position => true :: decide (position < 0) :: position.natAbs.bits

/-- Bits of the signed dyadic represented by `numerator / 2 ^ precision`.
Digits of the magnitude outside its represented places are zero. -/
def DyadicBitRequest.read (numerator : ℤ) (precision : ℕ) : DyadicBitRequest → Bool
  | .sign => decide (numerator < 0)
  | .digit position =>
    let index := (precision : ℤ) - position
    if 0 ≤ index then numerator.natAbs.testBit index.toNat else false

end Sandwich
