import SchubertSandwich.Paper.OmittedSeedCounting
import SchubertSandwich.RangeAvoidance.RecordFormat

/-! # The one-query request and its record field

A geometric input checks the format and padding of the record before sending it.
Incorrect formats and the short branches have fixed answers.
-/

noncomputable section

namespace Sandwich

open Complexity RangeAvoidance
open scoped Classical

/-- The record prefix vanishes on the original short branches. -/
def oneQueryRecordLength (x : List Bool) : ℕ :=
  if NontrivialCode (compressionContext x) then combinedRecordLength (compressionArity x) else 0

/-- A correctly formatted record yields the refutation question. Two constant requests
give deterministic rejection of malformed records and acceptance of the empty short record. -/
def oneQueryRequest (code : List Bool) : List Bool :=
  if NontrivialCode (compressionContext (pairFst code)) then
    if CombinedRecordFormat (compressionArity (pairFst code)) (pairSnd code) then
      true :: code
    else true :: pair [] []
  else [false]

/-- The input and record guards are both polynomial-time. -/
theorem oneQueryRequest_mem_FP : oneQueryRequest ∈ FP :=
  (nontrivialCode_fpPred.comp (mem_FP_comp pairFst_mem_FP compressionContext_mem_FP)).ite_mem_FP
    ((combinedRecordFormat_fpPred compressionArity_unary).ite_mem_FP
      (Cobham.cons_mem_FP true) (constFn_mem_FP (true :: pair [] [])))
    (constFn_mem_FP [false])

/-- The substantive question is the paired input and record after its format check. -/
theorem oneQueryRequest_pair (x record : List Bool) :
    oneQueryRequest (pair x record) =
      if NontrivialCode (compressionContext x) then
        if CombinedRecordFormat (compressionArity x) record then
          true :: pair x record
        else true :: pair [] []
      else [false] := by
  simp only [oneQueryRequest, pairFst_pair, pairSnd_pair]

end Sandwich
