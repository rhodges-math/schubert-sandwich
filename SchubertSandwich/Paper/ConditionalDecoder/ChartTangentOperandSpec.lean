import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentReads

/-! # One checked derivative-row read -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The table lists the previous gates first and the free coordinates within each row. -/
def chartDerivativeRows {ι : Type*} {count g k : ℕ} (order : ι ≃ Fin count)
    (rows : Fin k → ι → ι ⊕ Fin g) : List Bool :=
  bitstringListCode (List.ofFn fun i => bitstringListCode
    (List.ofFn fun j => indexedChartWire (fun a => (order a).val) (rows i (order.symm j))))

/-- Each completed gate contributes one row. -/
theorem chartDerivativeRows_count {ι : Type*} {count g k : ℕ} (order : ι ≃ Fin count)
    (rows : Fin k → ι → ι ⊕ Fin g) :
    (pairFst (chartDerivativeRows order rows)).length = k := by
  simp [chartDerivativeRows, bitstringListCode]

/-- The nested indexed read returns the designated derivative pointer. -/
theorem chartDerivativeRows_at {ι : Type*} {count g k : ℕ} (order : ι ≃ Fin count)
    (rows : Fin k → ι → ι ⊕ Fin g) (i : Fin k) (j : ι) :
    bitstringListAt (bitstringListAt (chartDerivativeRows order rows) i.val) (order j).val =
      indexedChartWire (fun a => (order a).val) (rows i j) := by
  unfold chartDerivativeRows
  rw [bitstringListAt_getElem, List.getElem_ofFn, bitstringListAt_getElem, List.getElem_ofFn]
  · rw [Equiv.symm_apply_apply]
  · simpa only [List.length_ofFn] using (order j).isLt
  · simpa only [List.length_ofFn] using i.isLt

/-- The operand code is its basis constant or a previously written derivative row. -/
theorem chartTangentOperand_spec {ι : Type*} [DecidableEq ι] {count g k : ℕ} (order : ι ≃ Fin count)
    (rows : Fin k → ι → ι ⊕ Fin g) (j : ι) (a : ι ⊕ Fin k) :
    let index := fun b : ι => (order b).val
    let e : RationalWireExpr (ι ⊕ Fin g) :=
      a.elim (fun i => .literal (if i = j then 1 else 0)) (fun i => .wire (rows i j))
    chartTangentOperand count (order j).val (chartDerivativeRows order rows) (indexedChartWire
      index a) =
      e.chartWord (chartSegmentCoordinate count index) := by
  dsimp only
  cases a with
  | inl i =>
    have he : (order i).val = (order j).val ↔ i = j := by
      rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
    simp only [chartTangentOperand, indexedChartWire, List.getElem?_cons_zero, Option.getD_some,
      Bool.false_eq_true, ite_false, chartBasisWord, List.drop_succ_cons, List.drop_zero,
      Nat.fromBitsLE_bits, Sum.elim_inl, he]
    exact chartLiteralWord_eq_expr _ _
  | inr i =>
    simp only [chartTangentOperand, indexedChartWire, List.getElem?_cons_zero, Option.getD_some,
      ite_true, List.drop_succ_cons, List.drop_zero, Nat.fromBitsLE_bits, Sum.elim_inr,
      chartDerivativeRows_count, min_eq_left i.isLt.le]
    rw [chartDerivativeRows_at, chartPublishedWireIndex_spec, chartVariableWord_eq_expr]

end Sandwich
