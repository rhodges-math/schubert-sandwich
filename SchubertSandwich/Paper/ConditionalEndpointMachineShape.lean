import SchubertSandwich.Paper.ConditionalEndpointFormulaSize
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.MachineHeader
import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabReadback
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic

/-! # The compact elimination header in the endpoint machine -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

attribute [local irreducible] targetMachineChartSource targetMachineGateTable

/-- The fixed spacing polynomial is evaluated at the rank stored on the machine input. -/
def endpointMachineSpacing (b : Polynomial ℕ) (source : List Bool) : ℕ :=
  b.eval (targetMachineRank source)

/-- The spacing polynomial in the rank has a polynomial-time unary value. -/
theorem endpointMachineSpacing_unary (b : Polynomial ℕ) : UnaryFn (endpointMachineSpacing b) :=
  polynomial_eval_unary b targetMachineRank_unary

/-- The common width remains a compact binary number, independently of the target length. -/
def endpointMachineWidth (b : Polynomial ℕ) (source : List Bool) : ℕ :=
  endpointCoefficientWidth (endpointMachineSpacing b source) (targetMachineDimension source)
    (Nat.fromBitsLE (targetMachineLengthWord source)) 4

/-- The only dependence on the table length in the input width is binary arithmetic. -/
theorem endpointMachineWidth_directory (b : Polynomial ℕ) :
    DirectoryNat (endpointMachineWidth b) := by
  let d := targetMachineDimension_unary
  let D := DirectoryNat.ofUnary d
  let l := DirectoryNat.read targetMachineLengthWord_mem_FP
  let radius := ((DirectoryNat.constant 4).mul D).mul (l.add (.constant 2))
  let spacing := DirectoryNat.ofUnary (endpointMachineSpacing_unary b)
  exact (((DirectoryNat.constant 4).max (spacing.mul radius)).add
    (DirectoryNat.ofUnary ((d.add (.const 5)).size))).add (.constant 1)

/-- The shape is computed from the already-compiled chart and the compact width. -/
def endpointMachineShape (b : Polynomial ℕ) (source : List Bool) : RealQEShape :=
  endpointSlabQueryShape (chartPacketFreeCount (targetMachineChartSource source))
    (pairFst (targetMachineGateTable source)).length (targetMachineDimension source)
    (endpointMachineWidth b source)

/-- The finite input header is produced in polynomial time before any oracle queries. -/
theorem endpointMachineShape_wire_mem_FP (b : Polynomial ℕ) :
    (fun x => (endpointMachineShape b x).wire) ∈ FP :=
  endpointSlabShape_wire_mem_FP (chartPacketFreeCount_unary.comp targetMachineChartSource_mem_FP)
    (UnaryFn.length (mem_FP_comp targetMachineGateTable_mem_FP pairFst_mem_FP))
    targetMachineDimension_unary (endpointMachineWidth_directory b)

/-- The five indexed strides are computable from the same short header fields. -/
theorem endpointMachineShape_strides (b : Polynomial ℕ) :
    let S := endpointMachineShape b
    DirectoryNat (fun x => (S x).denseLength) ∧
      DirectoryNat (fun x => (S x).literalLength) ∧ DirectoryNat (fun x => (S x).atomStride) ∧
      DirectoryNat (fun x => (S x).coefficientStride) ∧ DirectoryNat (fun x => (S x).nodeStride) :=
  by
    let f := chartPacketFreeCount_unary.comp targetMachineChartSource_mem_FP
    let g := UnaryFn.length (mem_FP_comp targetMachineGateTable_mem_FP pairFst_mem_FP)
    let d := targetMachineDimension_unary
    let width := endpointMachineWidth_directory b
    obtain ⟨vars, atoms, nodes⟩ := squaredSlabShape_sizes_unary (W := endpointMachineWidth b) f g d
    let constants := (d.mul (.const 4)).add (.const 1)
    exact qeDegreeTwoStrides_mem_FP (Shape := endpointMachineShape b) (fun _ => rfl)
      ((vars.add constants).add (.const 1)) (constants.add atoms)
      ((((UnaryFn.const 2).mul constants).add (.const 2)).add nodes) width

/-- With the decoded chart and bin table, the machine and symbolic elimination headers agree. -/
theorem endpointMachineShape_spec {ι : Type*} {d f L : ℕ}
    {source : List Bool} {p : TargetRationalProgram ι} {free : ι ≃ Fin f}
    {literals : RationalProgramLiterals p} {lo : ι → ℤ} {out : Fin d → Fin p.size}
    {Dout : Fin d → ι → Fin p.size} {bins : Fin d → Fin (targetRadiusExponent d L + 1)}
    (data : TargetSlabReadback source p free literals lo out Dout bins) (b : Polynomial ℕ)
    (s : ℕ) (pivot : Fin d) (full : Bool) (table : Fin L → Bool) :
    let spacing := endpointMachineSpacing b source
    endpointMachineShape b source = (endpointEliminationFormula p free literals.literal lo out
      Dout pivot full spacing s table bins).shape 2 (endpointCoefficientWidth spacing d L 4) := by
  unfold endpointMachineShape endpointMachineWidth
  dsimp only
  rw [data.freeCount, data.gateCount, data.dimension, data.tableLength,
    endpointEliminationFormula_shape]

end Sandwich
