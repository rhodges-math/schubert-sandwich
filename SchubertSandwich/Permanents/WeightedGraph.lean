import SchubertSandwich.Permanents.WeightedEncoding
import SchubertSandwich.Permanents.MatrixEncoding

/-! # A Boolean graph representing unsigned matrix entries

Original vertices come first. Each matrix entry has three private vertices per digit:
one prefix and two branches. The lowest digit is a direct edge; each further digit
enters its prefix and has two choices at every lower level. Unused private vertices loop.
-/

namespace Permanents

open Complexity Encodings LinearProgramming

/-- The original vertices and three private vertices per matrix-entry digit. -/
def weightedGraphOrder (code : List Bool) : ℕ :=
  weightedOrder code + 3 * (weightedOrder code * weightedOrder code * weightedWidth code)

/-- The source-to-target adjacency of the binary weight gadget, in row-major orientation. -/
def weightedGraphBit (code : List Bool) (row col : ℕ) : Bool :=
  let n := weightedOrder code
  let W := weightedWidth code
  let r := row - n
  let c := col - n
  let rowEdge := r / (3 * W)
  let colEdge := c / (3 * W)
  let rowStage := r / 3 % W
  let colStage := c / 3 % W
  let rowPart := r % 3
  let colPart := c % 3
  if row < n then
    if col < n then decide (0 < W) && ((weightedWordAt code row col)[0]?).getD false
    else decide (colEdge / n = row ∧ colStage = 0 ∧ 0 < colPart)
  else if col < n then
    decide (rowPart = 0 ∧ rowEdge % n = col ∧ rowStage + 1 < W) &&
      ((weightedWordAt code (rowEdge / n) col)[rowStage + 1]?).getD false
  else decide (row = col ∨ (rowEdge = colEdge ∧
    ((0 < rowPart ∧ colPart = 0 ∧ rowStage = colStage) ∨
      (rowPart = 0 ∧ 0 < colPart ∧ colStage = rowStage + 1))))

/-- The fixed-size Boolean matrix of all binary edge gadgets. -/
def weightedGraphMatrix (code : List Bool) :
    Matrix (Fin (weightedGraphOrder code)) (Fin (weightedGraphOrder code)) Bool :=
  fun i j => weightedGraphBit code i.val j.val

/-- The graph order is polynomial-time computable in unary. -/
theorem weightedGraphOrder_unary : UnaryFn weightedGraphOrder :=
  weightedOrder_unary.add ((UnaryFn.const 3).mul
    ((weightedOrder_unary.mul weightedOrder_unary).mul weightedWidth_unary))

end Permanents
