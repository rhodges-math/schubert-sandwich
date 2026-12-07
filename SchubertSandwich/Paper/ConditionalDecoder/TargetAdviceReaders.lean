import SchubertSandwich.Paper.ConditionalDecoder.TargetDecoderAdvice
import SchubertSandwich.Paper.ConditionalDecoder.SlabShiftWords

/-! # Read chart signs, the optional face and normal bins from advice -/

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses

/-- A chart's first field is its full list of semicircle flags. -/
theorem TargetChart.code_negative {n : ℕ} (c : TargetChart n) (i : Fin (2 * (n * n))) :
    (pairFst c.code)[i.val]?.getD false = c.negative i := by
  unfold TargetChart.code
  rw [pairFst_pair, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),
    List.getElem_ofFn]
  rfl

/-- The bin-width ruler has logarithmic rather than numerical length in the table size. -/
theorem targetBinWidth_unary {D L : List Bool → List Bool} (hd : D ∈ FP) (hl : L ∈ FP) :
    UnaryFn (fun x => targetBinWidth (Nat.fromBitsLE (D x)) (Nat.fromBitsLE (L x))) := by
  have hplus := binaryAddressAdd_mem_FP (targetRadiusExponent_bits_mem_FP hd hl)
    (constFn_mem_FP [true])
  apply (binSize_unary hplus).of_eq
  intro x
  simp [LinearProgramming.binValLE_eq_fromBitsLE, Nat.fromBitsLE_bits, targetBinWidth]
  rfl

end Sandwich
