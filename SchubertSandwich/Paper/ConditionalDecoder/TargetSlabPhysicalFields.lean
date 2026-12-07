import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabRequest
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineGraph
import SchubertSandwich.Paper.ConditionalDecoder.ChartCoordinateWords

/-! # Bounded selectors and shift words for the physical slab reader -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings RelativizedClasses

/-- The rank and free dimension are computed before reading any monomial addresses. -/
def targetSlabChart (x : List Bool) : List Bool := targetMachineChartSource (targetSlabSource x)

/-- The graph field contains the compiled program and derivative pointers. -/
def targetSlabGates (x : List Bool) : List Bool := targetMachineGateTable (targetSlabSource x)

/-- The chart source is written from the unchanged hardwired prefix. -/
theorem targetSlabChart_mem_FP : targetSlabChart ∈ FP :=
  mem_FP_comp targetSlabSource_mem_FP targetMachineChartSource_mem_FP

/-- All stored gate descriptors are computed from the fixed input. -/
theorem targetSlabGates_mem_FP : targetSlabGates ∈ FP :=
  mem_FP_comp targetSlabSource_mem_FP targetMachineGateTable_mem_FP

/-- The binary address saturates at the unary dimension before any term is expanded. -/
def targetSlabUnaryAddress (bound : ℕ) (word : List Bool) : ℕ :=
  min (Nat.fromBitsLE word) bound

/-- The saturated reader is polynomial in the bounded field length. -/
theorem targetSlabUnaryAddress_unary {B : List Bool → ℕ} {W : List Bool → List Bool}
    (hb : UnaryFn B) (hw : W ∈ FP) :
    UnaryFn (fun x => targetSlabUnaryAddress (B x) (W x)) := UnaryFn.fromBitsLE_min hw hb

/-- A free chart coordinate uses the lower bound minus one precisely in the angle block. -/
def targetSlabLowerNegative (chart : List Bool) (j : ℕ) : Prop :=
  let face := chartPacketFace chart
  let skip := if face[0]?.getD false then some (Nat.fromBitsLE (face.drop 2)) else none
  chartRadiusCount chart ≤ chartSourceIndex skip j

/-- The sign of the lower slab coordinate bound is decidable. -/
instance {chart : List Bool} {j : ℕ} : Decidable (targetSlabLowerNegative chart j) := by
  unfold targetSlabLowerNegative
  infer_instance

/-- The sign of the lower box bound is a comparison of two short coordinate positions. -/
theorem targetSlabLowerNegative_fpPred {X : List Bool → List Bool} {J : List Bool → ℕ}
    (hx : X ∈ FP) (hj : UnaryFn J) :
    FPPred (fun x => targetSlabLowerNegative (X x) (J x)) := by
  have face := mem_FP_comp hx chartPacketFace_mem_FP
  have hflag := FPPred.getBit face (UnaryFn.const 0)
  have addr := chartSourceIndex_bits_mem_FP (bits_mem_FP hj) (drop_mem_FP face (UnaryFn.const
    2)) hflag
  have rank := bits_mem_FP (chartRadiusCount_unary.comp hx)
  apply (binaryAddressLt_fpPred addr rank).not.of_iff
  intro x
  simp only [targetSlabLowerNegative, Nat.fromBitsLE_bits, Nat.not_lt, Function.comp_apply]

/-- A nonnegative dyadic shift uses the common bound and one short binary exponent. -/
def targetSlabShiftAt (degree : ℕ) (source : List Bool) (exponent : ℕ) : ℕ :=
  slabShift (targetMachineRadixExponent degree source) (targetMachineDimension source)
    (Nat.fromBitsLE (targetMachineLengthWord source)) exponent

/-- The shifted coefficient writer retains a binary value even when its numerator is enormous. -/
theorem targetSlabShiftAt_bits_mem_FP (degree : ℕ) {X E : List Bool → List Bool} (hx : X ∈ FP)
    (he : E ∈ FP) :
    (fun x => (targetSlabShiftAt degree (X x) (Nat.fromBitsLE (E x))).bits) ∈ FP := by
  have b := bits_mem_FP ((targetMachineRadixExponent_unary degree).comp hx)
  have d := bits_mem_FP (targetMachineDimension_unary.comp hx)
  have L := mem_FP_comp hx targetMachineLengthWord_mem_FP
  simpa only [targetSlabShiftAt, Nat.fromBitsLE_bits, Function.comp_apply] using
    slabShift_bits_mem_FP b d L he

end Sandwich
