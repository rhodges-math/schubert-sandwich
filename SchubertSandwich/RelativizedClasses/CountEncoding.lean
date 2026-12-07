import SchubertSandwich.Encodings.NaturalBinaryOutput

/-! # Canonical binary output for counting functions

Natural counts are represented by little-endian binary digits with no redundant high zeros.
Decoding this representation recovers the natural count exactly.
-/

namespace RelativizedClasses

/-- Canonical little-endian binary digits of a nonnegative count. -/
def binaryCountCode (value : ℕ) : List Bool := value.bits

/-- The binary answer represents the original count exactly. -/
theorem fromBitsLE_binaryCountCode (value : ℕ) :
    Nat.fromBitsLE (binaryCountCode value) = value := Nat.fromBitsLE_bits value

end RelativizedClasses
