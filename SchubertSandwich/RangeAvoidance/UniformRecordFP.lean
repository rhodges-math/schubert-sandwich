import SchubertSandwich.RangeAvoidance.UniformRecord
import SchubertSandwich.Encodings.IntEncode

/-!
# Polynomial-time reverse-record fields

The stop and state fields are read at unary polynomial-time widths and indices. Rewriting every
field in the prescribed format gives a polynomial-time canonical-code test.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The stopping index of an effective-width record is computable in unary polynomial time. -/
theorem decodeStop_unary {width : List Bool → ℕ} {code : List Bool → List Bool}
    (hwidth : UnaryFn width) (hcode : code ∈ FP) :
    UnaryFn fun z => decodeStop (width z) (code z) :=
  UnaryFn.leadingTrueLength (take_mem_FP hcode hwidth)

/-- Writing an effective-width unary stop field is polynomial-time. -/
theorem stopField_mem_FP {width stop : List Bool → ℕ}
    (hwidth : UnaryFn width) (hstop : UnaryFn stop) :
    (fun z => stopField (width z) (stop z)) ∈ FP :=
  Cobham.appendFn_mem_FP (hstop.replicate_mem_FP true)
    ((hwidth.sub hstop).replicate_mem_FP false)

/-- Reading a reverse state field at an effective index is polynomial-time. -/
theorem decodeReverseState_mem_FP {width index : List Bool → ℕ} {code : List Bool → List Bool}
    (hwidth : UnaryFn width) (hcode : code ∈ FP) (hindex : UnaryFn index) :
    (fun z => (decodeReverseState (width z) (code z) (index z)).val) ∈ FP :=
  blockOf_mem_FP hwidth (drop_mem_FP hcode hwidth) hindex

/-- Rewriting all fixed reverse-record fields is uniform polynomial-time. -/
theorem reserializeReverseCode_mem_FP {width : List Bool → ℕ} {code : List Bool → List Bool}
    (hwidth : UnaryFn width) (hcode : code ∈ FP) :
    (fun z => reserializeReverseCode (width z) (code z)) ∈ FP := by
  have hstop := decodeStop_unary hwidth hcode
  have hfield := blockOf_mem_FP (hwidth.comp pairFst_mem_FP)
    (drop_mem_FP (mem_FP_comp pairFst_mem_FP hcode) (hwidth.comp pairFst_mem_FP))
    (UnaryFn.length pairSnd_mem_FP)
  have hfield' : (fun y => blockOf (width (pairFst y))
      ((code (pairFst y)).drop (width (pairFst y))) (pairSnd y).length) ∈ FP := by
    simpa only [Function.comp_apply] using hfield
  have hfields := flatMap_range_mem_FP'
    (e := fun z i => blockOf (width z) ((code z).drop (width z)) i)
    (hwidth.add (UnaryFn.const 1)) hfield'
  exact Cobham.appendFn_mem_FP (stopField_mem_FP hwidth hstop) hfields

/-- Canonical formatting of a reverse code is a polynomial-time predicate. -/
theorem canonicalReverseCode_fpPred {width : List Bool → ℕ} {code : List Bool → List Bool}
    (hwidth : UnaryFn width) (hcode : code ∈ FP) :
    FPPred fun z => CanonicalReverseCode (width z) (code z) :=
  LinearProgramming.FPPred.eqString (reserializeReverseCode_mem_FP hwidth hcode) hcode

/-- State labels beyond the fixed number of slots are the prescribed padding string. -/
def reverseStateBits (width : ℕ) (padding code : List Bool) (index : ℕ) : List Bool :=
  if index < width + 1 then (decodeReverseState width code index).val else padding

/-- The total state reader agrees with the decoded record's defaulted list lookup. -/
theorem reverseStateBits_eq {m : ℕ} (padding : List.Vector Bool m) (code : List Bool) (i : ℕ) :
    reverseStateBits m padding.val code i =
      ((decodeReverseRecord m code).states.getD i padding).val := by
  by_cases hi : i < m + 1
  · rw [reverseStateBits, ite_eq_left hi, decodeReverseRecord_state m code padding i hi]
  · rw [reverseStateBits, ite_eq_right hi, List.getD_eq_default _ padding
      (by rw [decodeReverseRecord_length]; omega)]

/-- Reading a bounded state slot or its prescribed padding is uniform polynomial-time. -/
theorem reverseStateBits_mem_FP {width index : List Bool → ℕ}
    {padding code : List Bool → List Bool} (hwidth : UnaryFn width)
    (hpadding : padding ∈ FP) (hcode : code ∈ FP) (hindex : UnaryFn index) :
    (fun z => reverseStateBits (width z) (padding z) (code z) (index z)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.lt hindex (hwidth.add (UnaryFn.const 1)))
    (decodeReverseState_mem_FP hwidth hcode hindex) hpadding

/-- Both branches of the total state reader have the required fixed word width. -/
theorem reverseStateBits_length {width : ℕ} {padding : List Bool}
    (hpadding : padding.length = width) (code : List Bool) (i : ℕ) :
    (reverseStateBits width padding code i).length = width := by
  unfold reverseStateBits
  split
  · exact List.Vector.toList_length _
  · exact hpadding

/-- The decoded record's total state lookup is a polynomial-time bitstring function. -/
theorem reverseRecord_state_mem_FP {width index : List Bool → ℕ}
    {padding code : List Bool → List Bool} (hwidth : UnaryFn width)
    (hpadding : padding ∈ FP) (hcode : code ∈ FP) (hindex : UnaryFn index)
    (hpaddingLength : ∀ z, (padding z).length = width z) :
    (fun z => ((decodeReverseRecord (width z) (code z)).states.getD (index z)
      (⟨padding z, hpaddingLength z⟩ : List.Vector Bool (width z))).val) ∈ FP :=
  mem_FP_of_eq (reverseStateBits_mem_FP hwidth hpadding hcode hindex)
    (fun z => reverseStateBits_eq ⟨padding z, hpaddingLength z⟩ (code z) (index z))

end RangeAvoidance
