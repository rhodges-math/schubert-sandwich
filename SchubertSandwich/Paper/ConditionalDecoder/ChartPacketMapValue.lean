import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketIncidenceCoordinates
import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketPrimalSpec

/-! # The decoded chart's output is exactly the incidence map being tested -/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence Schubert.FinPermutation

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputPermutation
    chartFactorPositions

/-- The raw word agrees with the polar word after transport to the incidence coordinate sum. -/
theorem chartPacketWordCircuit_polar (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) (j : Fin 3)
      (x : c.Free → ℝ) :
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let hb := (inputIsBalanced_iff z hz).mp balanced
    let words := schubertWords u v w
    let idx := occurrenceIndexEquiv words ∘ packetIncidenceOccurrence words j
    let X := schubertSourceReindex u v w hb (c.lift x)
    (chartPacketWordCircuit z hz balanced c j).wires.matrix x =
      polarDiskWord (packetIncidenceWord words j)
        (fun i => X (sourceIndexEquiv words (.inl (idx i))))
        (fun i => X (sourceIndexEquiv words (.inr (.inl (idx i))))) := by
  dsimp only
  rw [chartPacketWordCircuit_eval]
  unfold polarDiskWord diskWord
  apply congrArg List.prod
  let h := packetIncidenceWord_length z hz j
  rw [List.ofFn_congr h]
  apply congrArg List.ofFn
  funext i
  let ii := (finCongr h).symm i
  have hii : finCongr h ii = i := (finCongr h).apply_symm_apply i
  have hlabel := packetIncidenceWord_label z hz j ii
  have hcoords := packetIncidenceSource_rotations z hz balanced c j ii
  dsimp only at hlabel hcoords
  rw [hii] at hlabel hcoords
  change diskRotation ⟨inputWordLabel j ii.val z, _⟩ _ = _
  have hlabel' : (⟨inputWordLabel j ii.val z,
      inputWordLabel_lt j ii.val z hz ii.isLt⟩ : Fin (inputDimension z - 1)) = _ :=
    Fin.ext hlabel
  have cast_eq : Fin.cast h.symm i = ii := Fin.ext rfl
  simp only [hlabel', cast_eq, Function.comp_apply, hcoords.1, hcoords.2,
    schubertSourceReindex_apply]

/-- A compiled diagonal phase agrees on the entire free coordinate space. -/
theorem chartPacketPhaseCircuit_eval (z : List Bool) (hn : 1 ≤ inputDimension z)
    (c : TargetChart (inputDimension z)) (second : Bool) (x : c.Free → ℝ) :
    (chartPacketPhaseCircuit z hn c second).wires.matrix x =
      phaseDiagonal (c.lift x ∘ chartPacketTerminalPosition _ hn second) := by
  unfold chartPacketPhaseCircuit
  rw [MatrixCircuit.ofExpressions_eval]
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [MatrixWireExpr.eval, orderedChartDiagonal, h, phaseDiagonal,
    chartPhaseExpr_eval, ComplexWireExpr.eval_real]

private theorem matrixCircuit_rowEval {ι : Type*} {n : ℕ} (M : MatrixCircuit ι n)
    (row : Fin n → Fin n) (x : ι → ℝ) (i j : Fin n) :
    (M.reindexRows row).wires.matrix x i j = M.wires.matrix x (row i) j := rfl

/-- The ordered first factor places the entries in the fixed incidence permutation frame. -/
theorem chartPacketFrameCircuit_eval (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) (x : c.Free → ℝ) :
    (chartPacketFrameCircuit z hz balanced c).wires.matrix x =
      incidenceRho (inputPermutation 0 z hz) * (chartPacketWordCircuit z hz balanced c
        0).wires.matrix x := by
  apply Matrix.ext
  intro i j
  unfold chartPacketFrameCircuit
  rw [matrixCircuit_rowEval, incidenceRho_mul_apply]

/-- Exact left and right incidence components from the physical table's inferred typed program. -/
theorem chartPacketIncidenceCircuit_eval (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart (inputDimension z))
    (x : c.Free → ℝ) :
    ((chartPacketIncidenceCircuit z hz balanced hn c false).wires.matrix x,
      (chartPacketIncidenceCircuit z hz balanced hn c true).wires.matrix x) =
      schubertIncidence (inputPermutation 0 z hz) (inputPermutation 1 z hz) (inputPermutation
        2 z hz)
        ((inputIsBalanced_iff z hz).mp balanced) (c.lift x) := by
  unfold chartPacketIncidenceCircuit
  simp only [Bool.false_eq_true, ite_false, ite_true, MatrixCircuit.product_eval,
    chartPacketFrameCircuit_eval,
    chartPacketWordCircuit_polar, chartPacketPhaseCircuit_eval]
  have hadj (M : MatrixCircuit c.Free (inputDimension z)) :
      M.adjoint.wires.matrix x = star (M.wires.matrix x) := matrixAdjointOrdered_eval M.wires x
  simp only [hadj, chartPacketWordCircuit_polar]
  have phase (side : Bool) :
      c.lift x ∘ chartPacketTerminalPosition (inputDimension z) hn side = fun i =>
        schubertSourceReindex (inputPermutation 0 z hz) (inputPermutation 1 z hz)
          (inputPermutation 2 z hz)
          ((inputIsBalanced_iff z hz).mp balanced) (c.lift x)
          (sourceIndexEquiv (schubertWords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
            (inputPermutation 2 z hz)) (.inr (.inr (if side then .inr i else .inl i)))) := by
    funext i
    simp only [Function.comp_apply, schubertSourceReindex_apply, packetIncidenceSource_terminal
      z hz balanced hn]
  rw [phase false, phase true]
  rfl

/-- The scalar outputs computed by the chart compiler are the exact real target coordinates. -/
theorem chartPacketTypedPrimal_eval (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (hn : 1 ≤ inputDimension z) (c : TargetChart (inputDimension z))
    (x : c.Free → ℝ) (a : Fin (2 * (inputDimension z * inputDimension z))) :
    (chartPacketTypedPrimal z hz balanced hn c).value x a =
      c.map (inputPermutation 0 z hz) (inputPermutation 1 z hz) (inputPermutation 2 z hz)
        ((inputIsBalanced_iff z hz).mp balanced) x a := by
  unfold chartPacketTypedPrimal
  rw [orderedTargetWires_eval, chartPacketIncidenceCircuit_eval z hz balanced hn c x]
  rfl

end Sandwich
