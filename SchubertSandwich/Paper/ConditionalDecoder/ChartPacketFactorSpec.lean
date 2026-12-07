import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketParameters
import SchubertSandwich.Paper.ConditionalDecoder.ChartMatrixCircuits

/-! # The physical disk factors have the paper's prescribed adjacent labels and coordinates -/

noncomputable section

namespace Sandwich

open Complexity Encodings CompactIncidence

attribute [local irreducible] chartDiskTable chartWireTable matrixFromExpressions
    matrixFromExpressionsLiterals

local notation "d[" n "]" => (2 * (n * n))

/-- The two coordinate positions of a word occurrence in the balanced source. -/
def chartFactorPositions (z : List Bool) (hz : ValidPermutationTriple z) (balanced
    : inputIsBalanced z)
    (c : TargetChart (inputDimension z)) (word : Fin 3) (i : Fin (inputWordLength word z)) :
    Fin d[inputDimension z] × Fin d[inputDimension z] := by
  let n := inputDimension z
  let k := chartPacketWordOffset word (chartSourcePacket z c) + i.val
  have h : k < n * (n - 1) := chartPacketOccurrence_lt z hz balanced c word i
  have hp : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  change Fin d[n] × Fin d[n]
  exact (⟨k, by omega⟩, ⟨n * (n - 1) + k, by omega⟩)

/-- Compile the matrix expression of the same finite disk occurrence. -/
def chartFactorCircuit (z : List Bool) (hz : ValidPermutationTriple z) (balanced
    : inputIsBalanced z)
    (c : TargetChart (inputDimension z)) (word : Fin 3) (i : Fin (inputWordLength word z)) :
    MatrixCircuit c.Free (inputDimension z) := by
  let args := chartFactorPositions z hz balanced c word i
  let label : Fin (inputDimension z - 1) := ⟨inputWordLabel word i.val z, inputWordLabel_lt word
    i.val z hz i.isLt⟩
  have hθ : ¬args.2.val < inputDimension z * (inputDimension z - 1) := by
    change ¬inputDimension z * (inputDimension z - 1) + _ < inputDimension z *
      (inputDimension z - 1)
    exact Nat.not_lt.mpr (Nat.le_add_right _ _)
  exact MatrixCircuit.ofExpressions (chartDiskExpr c label args.1 args.2 hθ)

private theorem chartPacketFactor_args (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z))
    (word : Fin 3) (i : Fin (inputWordLength word z)) :
    let a := chartFactorPositions z hz balanced c word i
    chartPacketFactor word (chartSourcePacket z c) i.val =
      chartDiskTable (inputDimension z) c.freeCount (inputWordLabel word i.val z)
        (chartRadialWords c.freeCount (c.face.map (fun f => (f.1.val.val, f.2))) a.1.val)
        (chartAngularWords c.freeCount (c.face.map (fun f => f.1.val.val)) a.2.val
          (c.negative a.2)) := by
  let packet := chartSourcePacket z c
  let k := chartPacketWordOffset word packet + i.val
  let args := chartFactorPositions z hz balanced c word i
  have ra := chartPacketRadius_source z c args.1
  have an := chartPacketAngle_source z c args.2
  have hfirst : args.1.val = k := rfl
  have hsecond : args.2.val = inputDimension z * (inputDimension z - 1) + k := rfl
  have hcount : chartRadiusCount packet = inputDimension z * (inputDimension z - 1) := by
    unfold chartRadiusCount
    rw [chartPacketRank_source]
  unfold chartPacketFactor
  dsimp only
  change chartDiskTable (chartPacketRank packet) (chartPacketFreeCount packet)
    (inputWordLabel word i.val (pairFst packet)) (chartPacketRadius packet k)
    (chartPacketAngle packet (chartRadiusCount packet + k)) = _
  rw [hcount, ← hsecond, ← hfirst]
  rw [chartPacketRank_source, chartPacketFreeCount_source, ra, an]
  have head : pairFst packet = z := pairFst_pair _ _
  rw [head]

/-- The chart packet's factor writer produces precisely the typed adjacent circuit. -/
theorem chartPacketFactor_spec (z : List Bool) (hz : ValidPermutationTriple z) (balanced
    : inputIsBalanced z)
    (c : TargetChart (inputDimension z)) (word : Fin 3) (i : Fin (inputWordLength word z)) :
    chartPacketFactor word (chartSourcePacket z c) i.val =
      (chartFactorCircuit z hz balanced c word i).code (fun j => (c.freeOrder j).val) := by
  let a := chartFactorPositions z hz balanced c word i
  let label : Fin (inputDimension z - 1) :=
    ⟨inputWordLabel word i.val z, inputWordLabel_lt word i.val z hz i.isLt⟩
  have hθ : ¬a.2.val < inputDimension z * (inputDimension z - 1) := by
    change ¬inputDimension z * (inputDimension z - 1) + _ < inputDimension z *
      (inputDimension z - 1)
    exact Nat.not_lt.mpr (Nat.le_add_right _ _)
  have h := chartPacketFactor_args z hz balanced c word i
  dsimp only at h
  have k := chartDiskTable_spec c label a.1 a.2 hθ
  dsimp only at k
  unfold MatrixCircuit.code chartFactorCircuit MatrixCircuit.ofExpressions
  exact Eq.trans h k

/-- Each typed disk factor is valid in the real chart and its bounded circuits have short
literals. -/
theorem chartFactorCircuit_valid (z : List Bool) (hz : ValidPermutationTriple z) (balanced
    : inputIsBalanced z)
    (c : TargetChart (inputDimension z)) (word : Fin 3) (i : Fin (inputWordLength word z)) :
    (chartFactorCircuit z hz balanced c word i).wires.program.Valid Set.univ 4 := by
  unfold chartFactorCircuit
  exact MatrixCircuit.ofExpressions_valid _ Set.univ (chartDiskExpr_valid c _ _ _ _ Set.univ)

/-- A factor costs at most sixty-four gates per scalar matrix entry. -/
theorem chartFactorCircuit_size_le (z : List Bool) (hz : ValidPermutationTriple z) (balanced
    : inputIsBalanced z)
    (c : TargetChart (inputDimension z)) (word : Fin 3) (i : Fin (inputWordLength word z)) :
    (chartFactorCircuit z hz balanced c word i).wires.program.size ≤
      inputDimension z * inputDimension z * 2 * 64 := by
  unfold chartFactorCircuit
  exact MatrixCircuit.ofExpressions_size_le _ (chartDiskExpr_gates_le c _ _ _ _)

end Sandwich
