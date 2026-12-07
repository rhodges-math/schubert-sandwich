import SchubertSandwich.Paper.ConditionalEndpointMachineResources
import SchubertSandwich.Paper.ConditionalEndpointRootCall
import SchubertSandwich.Paper.ConditionalEndpointRequestBound
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualPacketStart
import SchubertSandwich.RelativizedClasses.CircuitIteration.InitialConfiguration

/-! # Polynomial sizes for the complete endpoint computation -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses CircuitIteration

/-- A single magnitude width covers all padded coefficients and root digits. -/
def endpointMachineMagnitude (b : Polynomial ℕ) (gp : ℕ) (source : List Bool) : ℕ :=
  (endpointMachineWidth b source + 1) * endpointMachineFactor b gp source

/-- The magnitude bound is available in binary. -/
theorem endpointMachineMagnitude_directory (b : Polynomial ℕ) (gp : ℕ) :
    DirectoryNat (endpointMachineMagnitude b gp) :=
  ((endpointMachineWidth_directory b).add (.constant 1)).mul (endpointMachineFactor_directory b gp)

/-- The full numerator width only determines the length limit for the external digit request. -/
def endpointMachineNumeratorWidth (b : Polynomial ℕ) (gp : ℕ) (source : List Bool) : ℕ :=
  endpointMachineMagnitude b gp source + endpointMachinePrecision b source + 5

/-- The external request length can be bounded before interpreting the requested integer. -/
theorem endpointMachineRequestLength_unary (b : Polynomial ℕ) (gp : ℕ) :
    UnaryFn (fun x => endpointRequestLength (endpointMachinePrecision b x)
      (endpointMachineNumeratorWidth b gp x)) :=
  let precision := endpointMachinePrecision_directory b
  let magnitude := ((endpointMachineMagnitude_directory b gp).add precision).add (.constant 5)
  (((precision.add (.constant 2)).add magnitude).size_unary).add (.const 2)

/-- The common header budget includes the compact source, query shape, and maximum binary sizes. -/
def endpointAddressBudget (b : Polynomial ℕ) (gp : ℕ) (source : List Bool) : ℕ :=
  source.length + (endpointMachineShape b source).wire.length +
    (endpointMachineShape b source).literalLength.size +
    (endpointMachineFactor b gp source).size + (endpointMachineWidth b source).size +
    (endpointMachineMagnitude b gp source).size + (endpointMachinePrecision b source).size +
    (Nat.fromBitsLE (targetMachineLengthWord source)).size + (targetMachineDimension source).size +
    endpointRequestLength (endpointMachinePrecision b source) (endpointMachineNumeratorWidth b gp
      source) + 20

/-- Allocating a header budget never writes dense polynomials or their padded output slots. -/
theorem endpointAddressBudget_unary (b : Polynomial ℕ) (gp : ℕ) :
    UnaryFn (endpointAddressBudget b gp) := by
  let length := UnaryFn.length id_mem_FP
  let shape := UnaryFn.length (endpointMachineShape_wire_mem_FP b)
  let literals := (endpointMachineShape_strides b).2.1.size_unary
  let factor := (endpointMachineFactor_directory b gp).size_unary
  let width := (endpointMachineWidth_directory b).size_unary
  let magnitude := (endpointMachineMagnitude_directory b gp).size_unary
  let precision := (endpointMachinePrecision_directory b).size_unary
  let table := (DirectoryNat.read targetMachineLengthWord_mem_FP).size_unary
  let header := (((((length.add shape).add literals).add factor).add width).add magnitude).add
    precision
  exact (((header.add table).add targetMachineDimension_unary.size).add
    (endpointMachineRequestLength_unary b gp)).add (.const 20)

/-- A common frame bound for both indexed readers and the local scans. -/
def endpointFrameBudget {q r : ℕ} (elimination : TM q) (roots : TM r) (b : Polynomial ℕ)
    (geometry resource qePower qeConstant rootPower rootConstant : ℕ) (source : List Bool) : ℕ :=
  let addr := endpointAddressBudget b geometry source
  let qe := endpointQEAllowance b resource qePower qeConstant source
  let root := targetRootAllowance (endpointMachineFactor b geometry source)
    (endpointMachineMagnitude b geometry source) (endpointMachinePrecision b source)
    rootConstant rootPower
  1024 * (addr + qe + root) +
    windowStateWidth q (Fintype.card elimination.Q) (qe + 3) +
    windowStateWidth r (Fintype.card roots.Q) (root + 3)

/-- The complete local frame uses space polynomial in the compact chart source. -/
theorem endpointFrameBudget_unary {q r : ℕ} (elimination : TM q) (roots : TM r) (b : Polynomial ℕ)
    (geometry resource qePower qeConstant rootPower rootConstant : ℕ) :
    UnaryFn (endpointFrameBudget elimination roots b geometry resource qePower qeConstant rootPower
      rootConstant) := by
  let addr := endpointAddressBudget_unary b geometry
  let qe := endpointQEAllowance_unary b resource qePower qeConstant
  have root := targetRootAllowance_unary (endpointMachineFactor_directory b geometry)
    (endpointMachineMagnitude_directory b geometry) (endpointMachinePrecision_directory b)
    rootConstant rootPower
  have root' : UnaryFn (fun source => targetRootAllowance (endpointMachineFactor b geometry source)
      (endpointMachineMagnitude b geometry source) (endpointMachinePrecision b source)
      rootConstant rootPower) := by
    simpa only [Nat.fromBitsLE_bits] using root
  let qeWin := windowStateWidth_unary elimination (qe.add (.const 3))
  let rootWin := windowStateWidth_unary roots (root'.add (.const 3))
  exact (((UnaryFn.const 1024).mul ((addr.add qe).add root')).add qeWin).add rootWin

end Sandwich
