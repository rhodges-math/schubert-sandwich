import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentOperandSpec

/-! # The packed tangent gate agrees with the symbolic forward derivative -/

noncomputable section

namespace Sandwich

open Complexity Encodings RealAlgebraicSets

private theorem chartTangentTerm_binary {ι : Type*} {count g k : ℕ} (order : ι ≃ Fin count)
    (rows : Fin k → ι → ι ⊕ Fin g) (j : ι) (op : WireBinOp) (a b : ι ⊕ Fin k) (q : ℚ) :
    let index := fun i : ι => (order i).val
    let read := fun z => indexedChartWire index z
    let value := fun z => chartVariableWord (chartPublishedWireIndex count (read z))
    let tangent := fun z => chartTangentOperand count (order j).val (chartDerivativeRows order
      rows) (read z)
    chartTangentTerm count (count + g) (order j).val (chartDerivativeRows order rows)
      (chartArithmeticGateWord index q (op.gate a b)) =
      chartTangentWord (count + g) (chartBinaryTag op) (value a) (value b) (tangent a)
        (tangent b) := by
  dsimp only
  rw [chartBinaryTag_spec]
  cases op <;> simp [chartTangentTerm, chartBinaryTag]

/-- The primal and tangent reads implement precisely the symbolic template for one gate. -/
theorem chartTangentTerm_spec {ι : Type*} [DecidableEq ι] {count g k : ℕ} (order : ι ≃ Fin count)
    (D : Fin k → ι → ι ⊕ Fin g) (original : Fin k → Fin g)
    (hidentity : ∀ i, (original i).val = i.val) (j : ι)
    (gate : ArithmeticGate (ι ⊕ Fin k)) (q : ℚ) :
    let index := fun b : ι => (order b).val
    let value : (ι ⊕ Fin k) → RationalWireExpr (ι ⊕ Fin g) := fun a => .wire (Sum.map id original a)
    let tangent : (ι ⊕ Fin k) → RationalWireExpr (ι ⊕ Fin g) :=
      Sum.elim (fun i => .literal (if i = j then 1 else 0)) (fun i => .wire (D i j))
    chartTangentTerm count (count + g) (order j).val (chartDerivativeRows order D)
      (chartArithmeticGateWord index q gate) =
      (gateTangentExpr gate value tangent).chartWord (chartSegmentCoordinate count index) := by
  let index := fun b : ι => (order b).val
  let coord : ι ⊕ Fin g → ℕ := chartSegmentCoordinate count index
  let value : (ι ⊕ Fin k) → RationalWireExpr (ι ⊕ Fin g) := fun a => .wire (Sum.map id original a)
  let tangent : (ι ⊕ Fin k) → RationalWireExpr (ι ⊕ Fin g) :=
    Sum.elim (fun i => .literal (if i = j then 1 else 0)) (fun i => .wire (D i j))
  have hfit (a : ι ⊕ Fin g) : coord a < count + g := by
    cases a with
    | inl i => exact (order i).isLt.trans_le (Nat.le_add_right _ _)
    | inr i => exact Nat.add_lt_add_left i.isLt _
  let read := fun (a : ι ⊕ Fin k) => indexedChartWire index a
  have hv (a : ι ⊕ Fin k) : chartVariableWord (chartPublishedWireIndex count (read a)) =
      (value a).chartWord coord := by
    have ha : read a = indexedChartWire index (Sum.map id original a) := by
      cases a with
      | inl i => rfl
      | inr i => simp [read, indexedChartWire, hidentity]
    rw [ha, chartPublishedWireIndex_spec]
    exact chartVariableWord_eq_expr _ _
  have ht (a : ι ⊕ Fin k) : chartTangentOperand count (order j).val (chartDerivativeRows order D)
    (read a) =
      (tangent a).chartWord coord := chartTangentOperand_spec order D j a
  have hbinary (op : WireBinOp) (a b : ι ⊕ Fin k) :
      chartTangentTerm count (count + g) (order j).val (chartDerivativeRows order D)
        (chartArithmeticGateWord index q (op.gate a b)) =
        (gateTangentExpr (op.gate a b) value tangent).chartWord coord := by
    rw [chartTangentTerm_binary order D j op a b q]
    change chartTangentWord (count + g) (chartBinaryTag op)
      (chartVariableWord (chartPublishedWireIndex count (read a)))
      (chartVariableWord (chartPublishedWireIndex count (read b)))
      (chartTangentOperand count (order j).val (chartDerivativeRows order D) (read a))
      (chartTangentOperand count (order j).val (chartDerivativeRows order D) (read b)) = _
    rw [hv a, hv b, ht a, ht b, chartTangentWord_binary_spec op _ coord hfit]
    cases op <;> rfl
  change chartTangentTerm count (count + g) (order j).val (chartDerivativeRows order D)
      (chartArithmeticGateWord index q gate) = (gateTangentExpr gate value tangent).chartWord coord
  cases gate with
  | constant r => exact chartTangentWord_constant_spec _ coord _ _ _ _
  | add a b => exact hbinary .add a b
  | sub a b => exact hbinary .sub a b
  | mul a b => exact hbinary .mul a b
  | div a b => exact hbinary .div a b

end Sandwich
