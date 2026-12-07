import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketParameters
import SchubertSandwich.Paper.ConditionalDecoder.ChartMatrixCircuits

/-! # The packet's two terminal phase circuits at their exact source positions -/

noncomputable section

namespace Sandwich

open Complexity Encodings

attribute [local irreducible] chartDiagonalTable chartWireTable matrixFromExpressions
    matrixFromExpressionsLiterals

/-- Both terminal diagonal phase blocks follow all radial and disk-angle coordinates. -/
def chartPacketTerminalPosition (n : ℕ) (hn : 1 ≤ n) (second : Bool) (i : Fin n) :
    Fin (2 * (n * n)) :=
  ⟨2 * (n * (n - 1)) + (if second then n else 0) + i.val, by
    have h := i.isLt
    have hs : n * (n - 1) + n = n * n := by
      rw [← Nat.mul_succ, show (n - 1).succ = n by exact Nat.sub_add_cancel hn]
    cases second <;> simp <;> omega⟩

/-- A terminal angle lies beyond the radial subblock. -/
theorem chartPacketTerminalPosition_angle (n : ℕ) (hn : 1 ≤ n) (second : Bool) (i : Fin n) :
    ¬(chartPacketTerminalPosition n hn second i).val < n * (n - 1) := by
  change ¬2 * (n * (n - 1)) + (if second then n else 0) + i.val < n * (n - 1)
  omega

/-- Compile the finite phase matrix with the exact typed labels. -/
def chartPacketPhaseCircuit (z : List Bool) (hn : 1 ≤ inputDimension z)
    (c : TargetChart (inputDimension z)) (second : Bool) : MatrixCircuit c.Free
      (inputDimension z) :=
  MatrixCircuit.ofExpressions (orderedChartDiagonal c (chartPacketTerminalPosition _ hn second)
    (chartPacketTerminalPosition_angle _ hn second))

/-- The table examines diagonal coordinates only at valid indices. -/
private theorem chartDiagonalTable_congr_on (n coordinates : ℕ) (left right : ℕ → List Bool
    × List Bool)
    (agree : ∀ i : Fin n, left i.val = right i.val) :
    chartDiagonalTable n coordinates left = chartDiagonalTable n coordinates right := by
  unfold chartDiagonalTable orderedMatrixWord orderedBundleWord
  apply congrArg (fun table => chartBundleRun coordinates.bits table
    (List.replicate (chartBundleBudget coordinates (n * n * 2) 20 4) true))
  let entry (k : Fin (n * n * 2)) : List Bool :=
    let a := chartMatrixAddress n k.val
    if a.1.1 = a.1.2 then scalarComponentWord a.2 (right a.1.1)
    else chartLiteralWord (chartRationalWord 0)
  refine (chartExpressionTable_spec _ entry ?_).trans (chartExpressionTable_spec _ entry
    (fun _ => rfl)).symm
  intro k
  unfold entry
  obtain ⟨⟨⟨i, j⟩, e⟩, rfl⟩ := (chartMatrixOrder n).surjective k
  rw [chartMatrixAddress_spec]
  dsimp only
  rw [agree i]

/-- The fixed packet's phase reader uses the same diagonal expression circuit. -/
theorem chartPacketPhaseCircuit_spec (z : List Bool) (hn : 1 ≤ inputDimension z)
    (c : TargetChart (inputDimension z)) (second : Bool) :
    chartDiagonalTable (inputDimension z) c.freeCount (chartPacketTerminalPhase second
      (chartSourcePacket z c)) =
      (chartPacketPhaseCircuit z hn c second).code (fun a => (c.freeOrder a).val) := by
  let n := inputDimension z
  let phase := chartPacketTerminalPosition n hn second
  let valid := chartPacketTerminalPosition_angle n hn second
  let reference := fun i : ℕ =>
    if h : i < n then chartAngularWords c.freeCount (c.face.map (fun a => a.1.val.val))
      (phase ⟨i, h⟩).val (c.negative (phase ⟨i, h⟩)) else ([], [])
  have agree (i : Fin n) :
      chartPacketTerminalPhase second (chartSourcePacket z c) i.val = reference i.val := by
    have lhs : (chartPacketTerminalPhase second (chartSourcePacket z c) i.val) =
        chartPacketAngle (chartSourcePacket z c) (phase i).val := by
      unfold chartPacketTerminalPhase chartRadiusCount
      rw [chartPacketRank_source]
      rfl
    rw [lhs, show reference i.val = chartAngularWords c.freeCount (c.face.map (fun a =>
      a.1.val.val))
      (phase i).val (c.negative (phase i)) by exact dite_eq_left i.isLt]
    exact chartPacketAngle_source z c (phase i)
  have h := chartDiagonalTable_congr_on n c.freeCount _ reference agree
  have k := chartDiagonalTable_spec c phase valid
  dsimp only at k
  unfold chartPacketPhaseCircuit MatrixCircuit.code MatrixCircuit.ofExpressions
  exact Eq.trans h k

end Sandwich
