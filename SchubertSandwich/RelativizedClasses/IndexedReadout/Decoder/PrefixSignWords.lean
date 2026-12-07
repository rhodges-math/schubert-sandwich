import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordWords
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordPhases

/-! # The packed cursor for the sign of a cleared prefix coefficient -/

namespace RelativizedClasses

open Complexity CircuitIteration

private def prefixSignPayload (metadata : List Bool) (count cursor : List Bool) (found : Bool) :
    List Bool :=
  found :: pair metadata (pair count cursor)

private def prefixSignFields (frame : List Bool) : List Bool :=
  (phasedRecordPayload frame).drop 1

private theorem prefixSignFields_mem_FP : prefixSignFields ∈ FP :=
  drop_mem_FP phasedRecordPayload_mem_FP (UnaryFn.const 1)

end RelativizedClasses

