import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabAtomWorker

/-! # The bounded coefficient branches agree with the exact mathematical slab code -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems

/-- Collect the exact static numerical code using the fully compiled program at the prefix. -/
def targetMachineStaticAt (degree : ℕ) (source : List Bool) (start pivot slot : ℕ) (addr
    : SlabAtomAddress) :
    Option (List Bool) :=
  let chart := targetMachineChartSource source
  let gates := targetMachineGateTable source
  let f := chartPacketFreeCount chart
  let g := (pairFst gates).length
  let d := targetMachineDimension source
  let b := targetMachineRadixExponent degree source
  let L := Nat.fromBitsLE (targetMachineLengthWord source)
  slabPackedStaticCode f g d L b start pivot slot (fun i => chartGateAtAddress gates i.bits)
    (targetMachineOutputGate source) (targetMachineDerivativeGate source)
    (fun i => decide (targetSlabLowerNegative chart i)) (fun i => Nat.fromBitsLE (targetMachineBinAt
      source i)) addr

private theorem zeroSlabReply (bit : ℕ) : staticSlabCoefficientReply (smallShiftWord 0 0) bit.bits =
    [false, false] := by
  unfold smallShiftWord
  rw [staticSlabCoefficientReply_spec, ← ShiftedCoefficient.read_spec]
  cases bit <;> simp [signedCoefficientBit, ShiftedCoefficient.value]

end Sandwich
