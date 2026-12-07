import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordProgram

/-! # Save the first read while obtaining the second rounding bit -/

namespace Sandwich

open Complexity RelativizedClasses

private def roundingPairPayload (metadata : List Bool) (second done value : Bool) : List Bool :=
  true :: second :: done :: value :: metadata

end Sandwich

