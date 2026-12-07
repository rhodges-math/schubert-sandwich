import SchubertSandwich.Paper.ConditionalEndpointMachineShape

/-! # Compact degree and workspace bounds for the endpoint readers -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

attribute [local irreducible] targetMachineChartSource targetMachineGateTable endpointMachineWidth

/-- The geometric input size is independent of the coefficient bit width. -/
def endpointMachineGeometry (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  let shape := endpointMachineShape b x
  quantifiedVariableCount shape.blocks + shape.atomCount + shape.formulaSize + 3

/-- The rank-polynomial geometry header can be written in unary. -/
theorem endpointMachineGeometry_unary (b : Polynomial ℕ) : UnaryFn (endpointMachineGeometry b) := by
  let free := chartPacketFreeCount_unary.comp targetMachineChartSource_mem_FP
  let gates := UnaryFn.length (mem_FP_comp targetMachineGateTable_mem_FP pairFst_mem_FP)
  let dim := targetMachineDimension_unary
  obtain ⟨vars, atoms, nodes⟩ := squaredSlabShape_sizes_unary (W := endpointMachineWidth b)
    free gates dim
  let k := (dim.mul (.const 4)).add (.const 1)
  let v := vars.add k
  let a := k.add atoms
  let s := (((UnaryFn.const 2).mul k).add (.const 2)).add nodes
  refine (((v.add a).add s).add (.const 3)).of_eq (fun x => ?_)
  rfl

/-- The Renegar circuit pads each clause, atom and polynomial to the same factor. -/
def endpointMachineFactor (b : Polynomial ℕ) (power : ℕ) (x : List Bool) : ℕ :=
  2 ^ ((endpointMachineGeometry b x + 2) ^ power)

/-- The binary padding factor has only polynomially many digits. -/
theorem endpointMachineFactor_directory (b : Polynomial ℕ) (power : ℕ) :
    DirectoryNat (endpointMachineFactor b power) :=
  DirectoryNat.twoPow (((endpointMachineGeometry_unary b).add (.const 2)).pow_const power)

/-- The root precision is six places beyond the smallest target digit. -/
def endpointMachinePrecision (b : Polynomial ℕ) (x : List Bool) : ℕ :=
  endpointMachineSpacing b x * targetMachineDimension x *
    Nat.fromBitsLE (targetMachineLengthWord x) + 6

/-- The binary precision is computed by two products and an addition. -/
theorem endpointMachinePrecision_directory (b : Polynomial ℕ) :
    DirectoryNat (endpointMachinePrecision b) :=
  ((((DirectoryNat.ofUnary (endpointMachineSpacing_unary b)).mul
    (DirectoryNat.ofUnary targetMachineDimension_unary)).mul
      (DirectoryNat.read targetMachineLengthWord_mem_FP)).add (.constant 6))

/-- Reserve the work window for the indexed elimination machine. -/
def endpointQEAllowance (b : Polynomial ℕ) (power exponent constant : ℕ) (x : List Bool) : ℕ :=
  let shape := (endpointMachineShape b x).wire
  let R := (endpointMachineGeometry b x + (endpointMachineWidth b x + 2).size + 2) ^ power
  constant * ((R + 1) * (shape.length + 2 * R + 2)) ^ exponent

/-- The virtual readout need not allocate its coefficient stream to allocate this window. -/
theorem endpointQEAllowance_unary (b : Polynomial ℕ) (power exponent constant : ℕ) :
    UnaryFn (endpointQEAllowance b power exponent constant) := by
  let shape := UnaryFn.length (endpointMachineShape_wire_mem_FP b)
  let width := ((endpointMachineWidth_directory b).add (.constant 2)).size_unary
  let r := (((endpointMachineGeometry_unary b).add width).add (.const 2)).pow_const power
  let frame := (r.add (.const 1)).mul ((shape.add ((UnaryFn.const 2).mul r)).add (.const 2))
  exact (UnaryFn.const constant).mul (frame.pow_const exponent)

end Sandwich
