import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabAtomWorkerSpec
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabLiteralWorker
import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressBounds
import SchubertSandwich.Paper.ConditionalDecoder.OrderedSlabRelationSpec

/-! # The exact virtual input tape given by the decoded chart -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems

/-- Readback facts for a compiled chart and the finite bin table of its fixed packet. -/
structure TargetSlabReadback {ι : Type*} {d f L : ℕ} (source : List Bool)
    (p : TargetRationalProgram ι)
    (free : ι ≃ Fin f) (literals : RationalProgramLiterals p) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) : Prop where
  /-- Rank-derived target dimension. -/
  dimension : targetMachineDimension source = d
  /-- The binary table length is read exactly. -/
  tableLength : Nat.fromBitsLE (targetMachineLengthWord source) = L
  /-- The ordered coordinate map omits only a fixed radial face. -/
  freeCount : chartPacketFreeCount (targetMachineChartSource source) = f
  /-- The published circuit size is the number of delimited gate records. -/
  gateCount : (pairFst (targetMachineGateTable source)).length = p.size
  /-- Every arithmetic record keeps its exact two addresses or rational literal. -/
  gateAt (i : Fin p.size) : chartGateAtAddress (targetMachineGateTable source) i.val.bits =
    chartArithmeticGateWord (fun j => (free j).val) (literals.literal i) (p.gate i)
  /-- The source split distinguishes a radial lower zero and an angular lower minus one. -/
  lowerAt (j : ι) : lo j =
    if decide (targetSlabLowerNegative (targetMachineChartSource source) (free j).val) then
      -1 else 0
  /-- The chart-value outputs are published as gate addresses. -/
  outputAt (i : Fin d) : targetMachineOutputGate source i.val = (out i).val
  /-- The derivatives are published at their coordinate-labelled row and column. -/
  derivativeAt (i : Fin d) (j : ι) : targetMachineDerivativeGate source i.val (free j).val
    = (Dout i j).val
  /-- The fixed-width normal bins are read at these same coordinates. -/
  binAt (i : Fin d) : Nat.fromBitsLE (targetMachineBinAt source i.val) = (m i).val

variable {ι : Type*} [Fintype ι] {d f L : ℕ} {source : List Bool} {p : TargetRationalProgram ι}
  {free : ι ≃ Fin f} {literals : RationalProgramLiterals p} {lo : ι → ℤ}
  {out : Fin d → Fin p.size} {Dout : Fin d → ι → Fin p.size}
  {m : Fin d → Fin (targetRadiusExponent d L + 1)}

local notation "K" => Fintype.card (TargetSlabWires (d := d) p)

private theorem staticAt_code (data : TargetSlabReadback source p free literals lo out Dout m)
    (degree start : ℕ) (pivot : Fin d) (r : TargetSlabAtomLabel p d)
    (slot : ℕ) (hslot : slot < 3 ^ (K + 1)) :
    targetMachineStaticAt degree source start pivot.val slot (slabAtomAddressOfLabel free p r) =
      (shiftedSlabStaticCoefficient p literals.literal lo out Dout
        (targetMachineRadixExponent degree source) start m pivot r
        (slabOrderedMonomial p free slot)).map ShiftedCoefficient.code := by
  unfold targetMachineStaticAt
  simp only [data.dimension, data.tableLength, data.freeCount, data.gateCount]
  rw [← slabAtomAddress_spec free p r]
  exact slabPackedStaticCode_spec p free literals lo out Dout
    (fun i => decide (targetSlabLowerNegative (targetMachineChartSource source) i)) data.lowerAt
    (targetMachineRadixExponent degree source) start m pivot
    (fun i => chartGateAtAddress (targetMachineGateTable source) i.bits)
    (targetMachineOutputGate source) (targetMachineDerivativeGate source)
    (fun i => Nat.fromBitsLE (targetMachineBinAt source i)) data.gateAt data.outputAt
      data.derivativeAt data.binAt r hslot

end Sandwich
