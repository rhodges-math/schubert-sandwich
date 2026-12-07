import SchubertSandwich.Paper.ConditionalDecoder.EndpointBlockBits
import SchubertSandwich.Paper.ConditionalDecoder.EndpointCoefficientAddress
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualWorkerView
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision

/-! # Compact requests for the indexed root machine -/

namespace Sandwich

open Complexity RelativizedClasses Encodings

/-- The literal count is a product of the short degree and coefficient-width fields. -/
def rootBitLiteralLength (degree coefficientBits : ℕ) : ℕ :=
  (degree + 1) * (coefficientBits + 1)

end Sandwich

