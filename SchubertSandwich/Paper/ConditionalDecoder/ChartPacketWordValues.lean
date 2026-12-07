import SchubertSandwich.Paper.ConditionalDecoder.ChartPacketWordSpec
import SchubertSandwich.Paper.ConditionalChartWordWires

/-! # Chart factor and word values on the paper's polar source -/

noncomputable section

namespace Sandwich

open CompactIncidence Encodings

private theorem chartWordIdentityCircuit_eval {ι : Type*} (n : ℕ) (x : ι → ℝ) :
    (chartWordIdentityCircuit ι n).wires.matrix x = 1 := by
  rw [chartWordIdentityCircuit, MatrixCircuit.ofExpressions_eval]
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [chartIdentityExpr, MatrixWireExpr.eval, Matrix.one_apply, h,
    ComplexWireExpr.eval_real]

/-- The packet factor evaluates to the corresponding polar disk rotation. -/
theorem chartFactorCircuit_eval (z : List Bool) (hz : ValidPermutationTriple z) (balanced
    : inputIsBalanced z)
    (c : TargetChart (inputDimension z)) (word : Fin 3) (i : Fin (inputWordLength word z))
    (x : c.Free → ℝ) :
    let pair := chartFactorPositions z hz balanced c word i
    let a : Fin (inputDimension z - 1) := ⟨inputWordLabel word i.val z, inputWordLabel_lt word
      i.val z hz i.isLt⟩
    (chartFactorCircuit z hz balanced c word i).wires.matrix x =
      diskRotation a ((c.lift x pair.1 : ℂ) * unitPhase (c.lift x pair.2)) := by
  dsimp only
  unfold chartFactorCircuit
  rw [MatrixCircuit.ofExpressions_eval]
  apply chartDiskExpr_eval
  exact chartPacketOccurrence_lt z hz balanced c word i

/-- The complete word has the ordered product of its generated real and imaginary factors. -/
theorem chartPacketWordCircuit_eval (z : List Bool) (hz : ValidPermutationTriple z)
    (balanced : inputIsBalanced z) (c : TargetChart (inputDimension z)) (word : Fin 3)
      (x : c.Free → ℝ) :
    let label (i : Fin (inputWordLength word z)) : Fin (inputDimension z - 1) :=
      ⟨inputWordLabel word i.val z, inputWordLabel_lt word i.val z hz i.isLt⟩
    let coords := chartFactorPositions z hz balanced c word
    (chartPacketWordCircuit z hz balanced c word).wires.matrix x =
      diskWord label (fun i => (c.lift x (coords i).1 : ℂ) * unitPhase (c.lift x
        (coords i).2)) := by
  dsimp only
  unfold chartPacketWordCircuit
  rw [chartWordFold_eval, chartWordIdentityCircuit_eval, mul_one, List.map_ofFn]
  unfold diskWord
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact chartFactorCircuit_eval z hz balanced c word i x

end Sandwich
