import SchubertSandwich.Paper.ConditionalDecoder.ChartGateWords
import SchubertSandwich.LinearProgramming.Vectors.Blocks
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic

/-! # Copy a gate while renumbering its operand wires -/

namespace Sandwich

open Complexity RelativizedClasses LinearProgramming RealAlgebraicSets

/-- Constant words are unchanged. The two other fields are retargeted in place. -/
def retargetChartGateWord (wire : List Bool → List Bool) (code : List Bool) : List Bool :=
  if code.take 3 = [false, false, false] then code
  else code.take 3 ++ pair (wire (pairFst (code.drop 3))) (wire (pairSnd (code.drop 3)))

/-- The retargeted word has the exact gate numbering of the semantic change of coordinates. -/
theorem retargetChartGateWord_spec {ι κ : Type*} {g h : ℕ} (i : ι → ℕ) (j : κ → ℕ)
    (mapWire : (ι ⊕ Fin g) → (κ ⊕ Fin h)) (wire : List Bool → List Bool) (q : ℚ)
    (gate : ArithmeticGate (ι ⊕ Fin g))
    (correct : ∀ s, wire (indexedChartWire i s) = indexedChartWire j (mapWire s)) :
    retargetChartGateWord wire (chartArithmeticGateWord i q gate) =
      chartArithmeticGateWord j q (mapArithmeticGate mapWire gate) := by
  cases gate <;> simp [retargetChartGateWord, chartArithmeticGateWord, mapArithmeticGate, correct]

/-- Add an offset to an earlier gate reference, leaving a raw chart coordinate unchanged. -/
def shiftChartGateWire (offset : ℕ) (wire : List Bool) : List Bool :=
  if wire[0]?.getD false then true :: (offset + Nat.fromBitsLE (wire.drop 1)).bits else wire

/-- The offset is binary and the transformation writes one short numeral. -/
theorem shiftChartGateWire_mem_FP {F W : List Bool → List Bool} (hf : F ∈ FP) (hw : W ∈ FP) :
    (fun x => shiftChartGateWire (Nat.fromBitsLE (F x)) (W x)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.getBit hw (UnaryFn.const 0))
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true])
      (binaryAddressAdd_mem_FP hf (drop_mem_FP hw (UnaryFn.const 1)))) hw

/-- Shifting a segment's wires keeps the input labels and adds the size of the previous segment. -/
theorem shiftChartGateWire_spec {ι : Type*} {a b : ℕ} (index : ι → ℕ) (w : ι ⊕ Fin b) :
    shiftChartGateWire a (indexedChartWire index w) =
      indexedChartWire index (Sum.map id (Fin.natAdd a) w) := by
  cases w <;> simp [shiftChartGateWire, indexedChartWire, Nat.fromBitsLE_bits]

end Sandwich

