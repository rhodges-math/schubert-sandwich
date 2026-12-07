import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketFactorSpec

/-! # The full packet word produces the product of the original chart's ordered factors -/

noncomputable section

namespace Sandwich

open Complexity Encodings

attribute [local irreducible] chartWireTable chartIdentityWord chartWordRun matrixFromExpressions
  matrixFromExpressionsLiterals chartPacketFactor

/-- The empty word uses the real identity matrix. -/
def chartWordIdentityCircuit (ι : Type*) (n : ℕ) : MatrixCircuit ι n :=
  MatrixCircuit.ofExpressions (chartIdentityExpr ι n)

/-- The descriptor table for an empty factor list has only zero and unit literals. -/
theorem chartWordIdentityCircuit_valid (ι : Type*) (n : ℕ) :
    (chartWordIdentityCircuit ι n).wires.program.Valid Set.univ 4 := by
  apply MatrixCircuit.ofExpressions_valid
  intro i j
  have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4 := by decide
  have ho : (1 : ℚ).num.natAbs.size + (1 : ℚ).den.size ≤ 4 := by decide
  unfold chartIdentityExpr
  split
  · exact ⟨ho, hz⟩
  · exact ⟨hz, hz⟩

/-- An identity factor uses two constants per complex entry. -/
theorem chartWordIdentityCircuit_size (ι : Type*) (n : ℕ) :
    (chartWordIdentityCircuit ι n).wires.program.size ≤ (n * n * 2) * 2 :=
  MatrixCircuit.ofExpressions_size_le _ (fun _ _ => le_rfl)

/-- The typed incidence word stores its exact rational factors in their validated order. -/
def chartPacketWordCircuit (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) (word : Fin 3) :
    MatrixCircuit c.Free (inputDimension z) :=
  chartWordFold (chartWordIdentityCircuit c.Free (inputDimension z))
    (List.ofFn (chartFactorCircuit z hz balanced c word))

/-- The physical word fold compiles the same chart-factor circuit with the same published
outputs. -/
theorem chartPacketWord_spec (z : List Bool) (hz : ValidPermutationTriple z) (balanced
    : inputIsBalanced z)
    (c : TargetChart (inputDimension z)) (word : Fin 3) :
    chartPacketWord word (chartSourcePacket z c) =
      (chartPacketWordCircuit z hz balanced c word).code (fun j => (c.freeOrder j).val) := by
  let base := chartWordIdentityCircuit c.Free (inputDimension z)
  let factors := chartFactorCircuit z hz balanced c word
  let index := fun a : c.Free => (c.freeOrder a).val
  let fs := List.ofFn factors
  have hbase : chartIdentityWord (inputDimension z) c.freeCount = base.code index := by
    unfold base chartWordIdentityCircuit MatrixCircuit.ofExpressions MatrixCircuit.code
    exact chartIdentityWord_spec (inputDimension z) c.freeCount index (fun j =>
      (c.freeOrder j).isLt)
  have htable := chartExpressionTable_spec (chartPacketFactor word (chartSourcePacket z c))
    (fun i : Fin (inputWordLength word z) => (factors i).code index)
    (chartPacketFactor_spec z hz balanced c word)
  have hvalid (F : MatrixCircuit c.Free (inputDimension z)) (hF : F ∈ fs) :
      F.wires.program.Valid Set.univ 4 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hF
    exact chartFactorCircuit_valid z hz balanced c word j
  have hsize (F : MatrixCircuit c.Free (inputDimension z)) (hF : F ∈ fs) :
      F.wires.program.size ≤ inputDimension z * inputDimension z * 2 * 64 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hF
    exact chartFactorCircuit_size_le z hz balanced c word j
  unfold chartPacketWord
  dsimp only
  rw [chartPacketRank_source, chartPacketFreeCount_source,
    show pairFst (chartSourcePacket z c) = z from pairFst_pair z c.code, hbase, htable]
  have hrun := chartWordRun_spec base fs Set.univ index c.freeCount (fun j => (c.freeOrder j).isLt)
    (chartWordIdentityCircuit_valid _ _) (chartWordIdentityCircuit_size _ _) hvalid hsize
  unfold chartPacketWordCircuit
  simpa only [fs, base, factors, index, List.length_ofFn, List.map_ofFn, Function.comp_def]
    using hrun

end Sandwich
