import SchubertSandwich.Paper.ConditionalDecoder.TargetPhysicalPrefix
import SchubertSandwich.Paper.ConditionalDecoder.TargetAdviceReaders
import SchubertSandwich.Encodings.BitstringListRead
import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkVerified
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordWords

/-! # Locate a record in the decoder's computed prefix and indexed query -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

/-- The target dimension is the number of real Hermitian coordinates. -/
def targetMachineDimension (x : List Bool) : ℕ :=
  2 * (targetMachineRank x * targetMachineRank x)

/-- Target coordinates have a short unary ruler. -/
theorem targetMachineDimension_unary : UnaryFn targetMachineDimension :=
  (UnaryFn.const 2).mul (targetMachineRank_unary.mul targetMachineRank_unary)

/-- The normal bin fields precede the list of endpoint and small-gap records. -/
def targetMachineBinWord (x : List Bool) : List Bool := pairFst (pairSnd (pairSnd
    (targetMachineAdviceWord x)))

/-- This last field is the complete delimited record list. -/
def targetMachineRecords (x : List Bool) : List Bool := pairSnd (pairSnd (pairSnd
    (targetMachineAdviceWord x)))

/-- The normal bin fields are read by three delimiters. -/
theorem targetMachineBinWord_mem_FP : targetMachineBinWord ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp targetMachineAdviceWord_mem_FP pairSnd_mem_FP)
    pairSnd_mem_FP) pairFst_mem_FP

/-- The record list runs to the end of the advice field. -/
theorem targetMachineRecords_mem_FP : targetMachineRecords ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp targetMachineAdviceWord_mem_FP pairSnd_mem_FP)
    pairSnd_mem_FP) pairSnd_mem_FP

/-- The normal bin is returned in its compact binary field. -/
def targetMachineBinAt (x : List Bool) (i : ℕ) : List Bool :=
  let w := targetBinWidth (targetMachineDimension x) (Nat.fromBitsLE (targetMachineLengthWord x))
  blockOf w (targetMachineBinWord x) i

/-- The bit width remains polynomial even if the table length is exponential. -/
theorem targetMachineBinAt_mem_FP {X : List Bool → List Bool} {I : List Bool → ℕ}
    (hx : X ∈ FP) (hi : UnaryFn I) :
    (fun x => targetMachineBinAt (X x) (I x)) ∈ FP := by
  have hb := targetBinWidth_unary (bits_mem_FP (targetMachineDimension_unary.comp hx))
    (mem_FP_comp hx targetMachineLengthWord_mem_FP)
  have width := hb.of_eq (fun _ => by rw [Nat.fromBitsLE_bits])
  have table := mem_FP_comp (f := X) (g := targetMachineBinWord) hx targetMachineBinWord_mem_FP
  exact blockOf_mem_FP width table hi

end Sandwich
