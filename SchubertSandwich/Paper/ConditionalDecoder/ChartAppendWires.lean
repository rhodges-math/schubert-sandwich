import SchubertSandwich.Paper.ConditionalDecoder.ChartProgramFP
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision

/-! # Retarget the coordinates and local gates of an appended chart segment -/

namespace Sandwich

open Complexity RelativizedClasses LinearProgramming

/-- A reference appearing in the next segment either names an original coordinate, an old gate
now used as a coordinate, or a gate local to the next segment. -/
def appendChartWire (coordinates offset : ℕ) (wire : List Bool) : List Bool :=
  let address := Nat.fromBitsLE (wire.drop 1)
  if wire[0]?.getD false then true :: (offset + address).bits
  else if address < coordinates then wire
  else true :: (address - coordinates).bits

/-- Relocation uses only a tag, one binary comparison, and binary index arithmetic. -/
theorem appendChartWire_mem_FP {N O W : List Bool → List Bool}
    (hn : N ∈ FP) (ho : O ∈ FP) (hw : W ∈ FP) :
    (fun z => appendChartWire (Nat.fromBitsLE (N z)) (Nat.fromBitsLE (O z)) (W z)) ∈ FP := by
  have haddr := drop_mem_FP hw (UnaryFn.const 1)
  have hg := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (binaryAddressAdd_mem_FP ho haddr)
  have hbefore := binaryAddressLt_fpPred haddr hn
  have hold := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (binaryAddressSub_mem_FP haddr hn)
  exact FPPred.ite_mem_FP (FPPred.getBit hw (UnaryFn.const 0)) hg
    (FPPred.ite_mem_FP hbefore hw hold)

/-- The representation of old gates as external inputs in a following segment. -/
def chartSegmentCoordinate {ι : Type*} {offset : ℕ} (coordinates : ℕ) (index : ι → ℕ) :
    ι ⊕ Fin offset → ℕ :=
  Sum.elim index (fun old => coordinates + old.val)

/-- The semantic relocation uses exactly the same additions and switch of wire tags. -/
def chartSegmentWire {ι : Type*} (offset new : ℕ) :
    (ι ⊕ Fin offset) ⊕ Fin new → ι ⊕ Fin (offset + new)
  | .inl (.inl x) => .inl x
  | .inl (.inr g) => .inr (g.castAdd new)
  | .inr g => .inr (g.natAdd offset)

/-- The relocated bitstring is the exact code for the corresponding published wire. -/
theorem appendChartWire_spec {ι : Type*} (index : ι → ℕ) {coordinates offset new : ℕ}
    (hi : ∀ i, index i < coordinates) (wire : (ι ⊕ Fin offset) ⊕ Fin new) :
    appendChartWire coordinates offset (indexedChartWire (chartSegmentCoordinate coordinates
      index) wire) =
      indexedChartWire index (chartSegmentWire offset new wire) := by
  rcases wire with (i | g) | g
  · simp [appendChartWire, indexedChartWire, chartSegmentCoordinate, chartSegmentWire,
      Nat.fromBitsLE_bits, hi i]
  · have hn : ¬coordinates + g.val < coordinates := by omega
    simp [appendChartWire, indexedChartWire, chartSegmentCoordinate, chartSegmentWire,
      Nat.fromBitsLE_bits, hn]
  · simp [appendChartWire, indexedChartWire, chartSegmentWire, Nat.fromBitsLE_bits]

end Sandwich

