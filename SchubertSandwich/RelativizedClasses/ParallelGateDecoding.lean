import SchubertSandwich.RelativizedClasses.IndexedParallel
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Classes.P.Pairing
import Complexitylib.Classes.P.StringAccess
import Complexitylib.Mathlib.NatBits

/-! # Total polynomial-time reading of layered Boolean gate descriptions -/

namespace RelativizedClasses

open Complexity

private def operandBit (width : ℕ) (prior address : List Bool) : Bool :=
  prior[min (Nat.fromBitsLE address) width]?.getD false

/-- Read a gate on the preceding wire values. Malformed tags and operands are total. -/
def readGate (width : ℕ) (prior instruction : List Bool) : Bool :=
  let first := instruction[0]?.getD false
  let second := instruction[1]?.getD false
  let third := instruction[2]?.getD false
  let operands := instruction.drop 3
  let direct := operandBit width prior operands
  let left := operandBit width prior (pairFst operands)
  let right := operandBit width prior (pairSnd operands)
  (!first && !second && third) ||
    (!first && second && ((third && !direct) || (!third && direct))) ||
    (first && !second && ((third && (left || right)) || (!third && (left && right))))

private theorem operandBit_ofFn {width : ℕ} (prior : Fin width → Bool) (wire : Fin width) :
    operandBit width (List.ofFn prior) wire.val.bits = prior wire := by
  rw [operandBit, Nat.fromBitsLE_bits, min_eq_left wire.isLt.le]
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

/-- A gate's canonical description is read as the corresponding Boolean operation. -/
theorem readGate_code {width : ℕ} (prior : Fin width → Bool) (gate : ParallelBitGate width) :
    readGate width (List.ofFn prior) gate.code = gate.eval prior := by
  cases gate <;> simp [readGate, ParallelBitGate.code, ParallelBitGate.eval, operandBit_ofFn]

private theorem operandBit_fpPred {width : List Bool → ℕ}
    {prior address : List Bool → List Bool} (hw : UnaryFn width)
    (hp : prior ∈ FP) (ha : address ∈ FP) :
    FPPred (fun data => operandBit (width data) (prior data) (address data) = true) :=
  FPPred.getBit hp (UnaryFn.fromBitsLE_min ha hw)

/-- A gate can be read in polynomial time from polynomial-time code and preceding wires. -/
theorem readGate_fpPred {width : List Bool → ℕ} {prior instruction : List Bool → List Bool}
    (hw : UnaryFn width) (hp : prior ∈ FP) (hi : instruction ∈ FP) :
    FPPred (fun data => readGate (width data) (prior data) (instruction data) = true) := by
  have ha := FPPred.getBit hi (UnaryFn.const 0)
  have hb := FPPred.getBit hi (UnaryFn.const 1)
  have hc := FPPred.getBit hi (UnaryFn.const 2)
  have hoperands := drop_mem_FP hi (UnaryFn.const 3)
  have hd := operandBit_fpPred hw hp hoperands
  have hl := operandBit_fpPred hw hp (mem_FP_comp hoperands pairFst_mem_FP)
  have hr := operandBit_fpPred hw hp (mem_FP_comp hoperands pairSnd_mem_FP)
  have constant := (ha.not.and hb.not).and hc
  have unary := (ha.not.and hb).and ((hc.and hd.not).or (hc.not.and hd))
  have binary := (ha.and hb.not).and ((hc.and (hl.or hr)).or (hc.not.and (hl.and hr)))
  refine ((constant.or unary).or binary).of_iff fun data => ?_
  simp only [readGate, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true_eq_eq_false,
    Bool.eq_false_iff,
    Function.comp_apply]

end RelativizedClasses
