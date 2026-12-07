import SchubertSandwich.RangeAvoidance.UniformTreeCodec
import SchubertSandwich.RangeAvoidance.UniformReverseNP
import SchubertSandwich.Encodings.BitCount

/-!
# Polynomial-time first-record field readers

The address and roots are read from their fixed fields. Counting the right turns is a bounded
bit count, so the compressed sibling list and its padding remain polynomial-time computable.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The decoded first-record address is a polynomial-time prefix read. -/
theorem failureAddress_mem_FP {height : List Bool → ℕ} {code : List Bool → List Bool}
    (hheight : UnaryFn height) (hcode : code ∈ FP) :
    (fun z => failureAddress (height z) (code z)) ∈ FP :=
  take_mem_FP (drop_mem_FP hcode hheight) (decodeStop_unary hheight hcode)

/-- Any fixed root slot is read in polynomial time at unary effective widths and indices. -/
theorem failureRootSlot_mem_FP {width height index : List Bool → ℕ}
    {code : List Bool → List Bool} (hwidth : UnaryFn width) (hheight : UnaryFn height)
    (hcode : code ∈ FP) (hindex : UnaryFn index) :
    (fun z => (failureRootSlot (width z) (height z) (code z) (index z)).val) ∈ FP :=
  blockOf_mem_FP hwidth (drop_mem_FP hcode ((UnaryFn.const 2).mul hheight)) hindex

/-- The decoded root list returns its prescribed zero padding outside active slots. -/
theorem failureRootAt_decode_mem_FP {width height index : List Bool → ℕ}
    {code : List Bool → List Bool} (hwidth : UnaryFn width) (hheight : UnaryFn height)
    (hcode : code ∈ FP) (hindex : UnaryFn index) :
    (fun z => (failureRootAt (width z)
      (decodeFailureRecord (width z) (height z) (code z)) (index z)).val) ∈ FP := by
  have hcount := Encodings.countTrue_unary (failureAddress_mem_FP hheight hcode)
  have htest := FPPred.lt hindex (hcount.add (UnaryFn.const 2))
  apply mem_FP_of_eq (FPPred.ite_mem_FP htest
    (failureRootSlot_mem_FP hwidth hheight hcode hindex) (zeroWord_mem_FP hwidth))
  intro z
  rw [failureRootAt_decodeFailureRecord]
  split <;> rfl

/-- Canonical reserialization of the first record is uniform polynomial-time. -/
theorem reserializeFailureCode_mem_FP {width height : List Bool → ℕ}
    {code : List Bool → List Bool} (hwidth : UnaryFn width) (hheight : UnaryFn height)
    (hcode : code ∈ FP) :
    (fun z => reserializeFailureCode (width z) (height z) (code z)) ∈ FP := by
  have haddress := failureAddress_mem_FP hheight hcode
  have hfield := failureRootAt_decode_mem_FP (hwidth.comp pairFst_mem_FP)
    (hheight.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hcode) UnaryFn.index
  have hfield' : (fun y => (failureRootAt (width (pairFst y))
      (decodeFailureRecord (width (pairFst y)) (height (pairFst y)) (code (pairFst y)))
        (pairSnd y).length).val) ∈ FP := by
    simpa only [Function.comp_apply] using hfield
  have hroots := flatMap_range_mem_FP'
    (e := fun z i => (failureRootAt (width z)
      (decodeFailureRecord (width z) (height z) (code z)) i).val)
    (hheight.add (UnaryFn.const 2)) hfield'
  exact Cobham.appendFn_mem_FP (stopField_mem_FP hheight (UnaryFn.length haddress))
    (Cobham.appendFn_mem_FP (blockOf_mem_FP hheight haddress (UnaryFn.const 0)) hroots)

/-- Canonical formatting of the whole first-record wire is polynomial-time decidable. -/
theorem canonicalFailureCode_fpPred {width height : List Bool → ℕ}
    {code : List Bool → List Bool} (hwidth : UnaryFn width) (hheight : UnaryFn height)
    (hcode : code ∈ FP) :
    FPPred fun z => CanonicalFailureCode (width z) (height z) (code z) :=
  LinearProgramming.FPPred.eqString (reserializeFailureCode_mem_FP hwidth hheight hcode) hcode

end RangeAvoidance
