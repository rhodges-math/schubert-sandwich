import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketProgram
import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketWordSpec
import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketPhaseSpec
import SchubertSandwich.Paper.ConditionalDecoder.ChartAdjointSpec
import SchubertSandwich.Paper.ConditionalDecoder.TargetWiresOrdered

/-! # Exact physical compilation of the two incidence words and the target readout -/

noncomputable section

namespace Sandwich

open Complexity Encodings

attribute [local irreducible] chartWireTable chartPacketWord chartPacketPrimal chartMatrixMultiply
  chartAdjointTable chartTargetTable chartReindexRows orderedTargetWires matrixAdjointOrdered
    matrixProductOrdered

/-- Relabel the saved rows according to the given first-frame permutation. -/
def MatrixCircuit.reindexRows {ι : Type*} {n : ℕ} (M : MatrixCircuit ι n) (row : Fin n → Fin n) :
    MatrixCircuit ι n :=
  ⟨chartReindexedMatrix row M.wires, M.literals⟩

/-- The same ordered adjoint stage publishes the corresponding rational literal descriptors. -/
def MatrixCircuit.adjoint {ι : Type*} {n : ℕ} (M : MatrixCircuit ι n) : MatrixCircuit ι n :=
  ⟨matrixAdjointOrdered M.wires, matrixAdjointOrderedLiterals M.wires M.literals⟩

/-- The first frame consists of the reversed image row applied to its ordered incidence word. -/
def chartPacketFrameCircuit (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) : MatrixCircuit c.Free
      (inputDimension z) :=
  (chartPacketWordCircuit z hz balanced c 0).reindexRows (fun i => Fin.revPerm (inputPermutation
    0 z hz i))

/-- The two incidence matrices share their first word and have their own phases and adjointed
words. -/
def chartPacketIncidenceCircuit (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart (inputDimension z))
    (right : Bool) : MatrixCircuit c.Free (inputDimension z) :=
  let first := chartPacketFrameCircuit z hz balanced c
  let phase := chartPacketPhaseCircuit z hn c right
  let second := chartPacketWordCircuit z hz balanced c (if right then 2 else 1)
  (first.product phase).product second.adjoint

/-- The common typed program for the published compact target coordinates. -/
def chartPacketTypedPrimal (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart
      (inputDimension z)) :
    LabelledWires c.Free (Fin (2 * (inputDimension z * inputDimension z))) :=
  orderedTargetWires (chartPacketIncidenceCircuit z hz balanced hn c false).wires
    (chartPacketIncidenceCircuit z hz balanced hn c true).wires

/-- Literal descriptors retain the numerators and denominators of the typed compact program. -/
def chartPacketTypedLiterals (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart
      (inputDimension z)) :
    RationalProgramLiterals (chartPacketTypedPrimal z hz balanced hn c).program :=
  let p := chartPacketIncidenceCircuit z hz balanced hn c false
  let q := chartPacketIncidenceCircuit z hz balanced hn c true
  orderedTargetLiterals p.wires q.wires p.literals q.literals

/-- Relabeling a matrix moves only its published pointers in the packet. -/
theorem MatrixCircuit.reindexRows_code {ι : Type*} {n : ℕ} (M : MatrixCircuit ι n)
    (raw : ℕ → ℕ) (row : Fin n → Fin n) (hrow : ∀ i, raw i.val = (row i).val)
    (index : ι → ℕ) :
    chartReindexRows n raw (M.code index) = (M.reindexRows row).code index := by
  unfold MatrixCircuit.code MatrixCircuit.reindexRows
  exact chartReindexRows_spec raw row hrow M.wires index M.literals

/-- Taking an adjoint preserves the coordinate labels of its encoded output. -/
theorem MatrixCircuit.adjoint_code {ι : Type*} {n : ℕ} (M : MatrixCircuit ι n) (index : ι → ℕ)
    (coordinates : ℕ) (hindex : ∀ i, index i < coordinates) :
    chartAdjointTable n coordinates (M.code index) = M.adjoint.code index := by
  exact chartAdjointTable_spec M.wires M.literals index coordinates hindex

/-- A chart product combines its two encoded matrices and their associated live references. -/
theorem MatrixCircuit.product_code {ι : Type*} {n : ℕ} (M N : MatrixCircuit ι n) (index : ι → ℕ)
    (coordinates : ℕ) (hindex : ∀ i, index i < coordinates) :
    chartMatrixMultiply n coordinates (M.code index) (N.code index) = (M.product N).code index := by
  exact chartMatrixMultiply_spec M.wires N.wires M.literals N.literals index coordinates hindex

private theorem chartTargetTable_code {ι : Type*} {n : ℕ} (M N : MatrixCircuit ι n) (index : ι → ℕ)
    (coordinates : ℕ) (hindex : ∀ i, index i < coordinates) :
    chartTargetTable n coordinates (M.code index) (N.code index) =
      chartWireTable (orderedTargetWires M.wires N.wires) (Equiv.refl _) index
        (orderedTargetLiterals M.wires N.wires M.literals N.literals) := by
  unfold MatrixCircuit.code
  exact chartTargetTable_spec M.wires N.wires M.literals N.literals index coordinates hindex

/-- The computed first-frame gate table is the typed product at its prescribed row. -/
theorem chartPacketFrameCircuit_spec (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) :
    chartReindexRows (inputDimension z) (inputRhoRow z) (chartPacketWord 0 (chartSourcePacket
      z c)) =
      (chartPacketFrameCircuit z hz balanced c).code (fun i => (c.freeOrder i).val) := by
  rw [chartPacketWord_spec z hz balanced c 0]
  unfold chartPacketFrameCircuit
  exact MatrixCircuit.reindexRows_code (chartPacketWordCircuit z hz balanced c 0) (inputRhoRow z)
    (fun i => Fin.revPerm (inputPermutation 0 z hz i)) (inputRhoRow_eq_rev z hz)
    (fun i => (c.freeOrder i).val)

attribute [local irreducible] chartPacketWordCircuit chartPacketPhaseCircuit chartPacketFrameCircuit

/-- The physical compiler performs exactly the indicated products and saved target extension. -/
theorem chartPacketPrimal_spec (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart
      (inputDimension z)) :
    chartPacketPrimal (chartSourcePacket z c) =
      chartWireTable (chartPacketTypedPrimal z hz balanced hn c) (Equiv.refl _)
        (fun i => (c.freeOrder i).val) (chartPacketTypedLiterals z hz balanced hn c) := by
  let left := chartPacketIncidenceCircuit z hz balanced hn c false
  let right := chartPacketIncidenceCircuit z hz balanced hn c true
  let index (i : c.Free) := (c.freeOrder i).val
  have hindex (i : c.Free) : index i < c.freeCount := (c.freeOrder i).isLt
  have raw :
      chartPacketPrimal (chartSourcePacket z c) =
        chartTargetTable (inputDimension z) c.freeCount (left.code index) (right.code index) := by
    unfold chartPacketPrimal
    dsimp only
    rw [chartPacketRank_source, chartPacketFreeCount_source,
      show pairFst (chartSourcePacket z c) = z from pairFst_pair z c.code,
        chartPacketFrameCircuit_spec z hz balanced c]
    rw [chartPacketWord_spec z hz balanced c 1, chartPacketWord_spec z hz balanced c 2]
    rw [chartPacketPhaseCircuit_spec z hn c false, chartPacketPhaseCircuit_spec z hn c true]
    rw [MatrixCircuit.adjoint_code _ _ _ hindex, MatrixCircuit.adjoint_code _ _ _ hindex]
    repeat rw [MatrixCircuit.product_code _ _ _ _ hindex]
    rfl
  rw [raw]
  unfold chartPacketTypedPrimal chartPacketTypedLiterals
  exact chartTargetTable_code left right index c.freeCount hindex

end Sandwich
