import SchubertSandwich.Permanents.OrientationAllocationRead
import SchubertSandwich.Encodings.NaturalRecord

/-! # Encoding the complete interval allocation problem -/

namespace Permanents

open Complexity Encodings

/-- Write the site count and the two inclusive endpoints of every ordered job interval. -/
def AllocationWireFields.code (fields : AllocationWireFields) : List Bool :=
  let m := fields.sites
  pair (List.replicate m true)
    (pair (naturalRecordCode (2 * m) fields.jobLeft)
      (naturalRecordCode (2 * m) fields.jobRight))

/-- All interval endpoints are computed and serialized in polynomial time. -/
theorem AllocationWireFields.Readable.code_mem_FP {F : List Bool → AllocationWireFields}
    (h : AllocationWireFields.Readable F) : (fun z => (F z).code) ∈ FP := by
  have hm := h.sites
  have hcount := (UnaryFn.const 2).mul hm
  have hfields := h.comp pairFst_mem_FP
  have hlo := hfields.jobLeft UnaryFn.index
  have hhi := hfields.jobRight UnaryFn.index
  exact mem_FP_pair hm.mem_FP
    (mem_FP_pair (naturalRecordCode_mem_FP hcount hlo) (naturalRecordCode_mem_FP hcount hhi))

end Permanents
