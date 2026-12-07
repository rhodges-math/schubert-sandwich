import SchubertSandwich.Paper.ConditionalDecoder.MatrixSavedScalars

/-! # Packed scalar terms of the shared matrix product -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Produce the real or imaginary contribution at the inner matrix index. -/
def chartMatrixProductTerm (n coordinates extended i j k : ℕ) (imaginary : Bool)
    (wires : List Bool) : List Bool :=
  let A := chartMatrixSavedScalar n coordinates 0 i k
  let B := chartMatrixSavedScalar n coordinates (n * n * 2) k j
  let x := chartBinaryWord extended .mul (A false wires) (B imaginary wires)
  let y := chartBinaryWord extended .mul (A true wires) (B (!imaginary) wires)
  chartBinaryWord extended (if imaginary then .add else .sub) x y

/-- Each matrix term uses four saved wire reads and three gates. -/
theorem chartMatrixProductTerm_mem_FP {N I J K : List Bool → ℕ} {C E W : List Bool → List Bool}
    (hn : UnaryFn N) (hi : UnaryFn I) (hj : UnaryFn J) (hk : UnaryFn K)
    (hc : C ∈ FP) (he : E ∈ FP) (hw : W ∈ FP) (imaginary : Bool) :
    (fun x => chartMatrixProductTerm (N x) (Nat.fromBitsLE (C x)) (Nat.fromBitsLE (E x)) (I x) (J x)
      (K x) imaginary (W x)) ∈ FP := by
  have hoff := (hn.mul hn).mul (UnaryFn.const 2)
  have ha := fun b => chartMatrixSavedScalar_mem_FP hn (UnaryFn.const 0) hi hk hc hw b
  have hb := fun b => chartMatrixSavedScalar_mem_FP hn hoff hk hj hc hw b
  exact chartBinaryWord_mem_FP (if imaginary then .add else .sub) he
    (chartBinaryWord_mem_FP .mul he (ha false) (hb imaginary))
    (chartBinaryWord_mem_FP .mul he (ha true) (hb (!imaginary)))

/-- Keep the left matrix labels at their original offsets. -/
theorem chartMatrixMergedOrder_left {n : ℕ} (i j : Fin n) (b : Bool) :
    (((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
      (Sum.inl ((i, j), b))).val = chartMatrixSaveIndex n 0 i.val j.val b := by
  change (chartMatrixOrder n ((i, j), b)).val = _
  rw [chartMatrixOrder_apply]
  simp [chartMatrixSaveIndex]

/-- Offset the right matrix labels by the number of left matrix outputs. -/
theorem chartMatrixMergedOrder_right {n : ℕ} (i j : Fin n) (b : Bool) :
    (((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
      (Sum.inr ((i, j), b))).val = chartMatrixSaveIndex n (n * n * 2) i.val j.val b := by
  change n * n * 2 + (chartMatrixOrder n ((i, j), b)).val = _
  rw [chartMatrixOrder_apply]
  simp [chartMatrixSaveIndex]

/-- The arithmetic subtable reads the merged operands and implements the typed scalar
contribution. -/
theorem chartMatrixProductTerm_spec {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (index : ι → ℕ) (coordinates : ℕ) (hindex : ∀ i, index i < coordinates)
    (lits : RationalProgramLiterals (p.merge q).program) (i j k : Fin n) (imaginary : Bool) :
    let order := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
    let table := chartWireTable (p.merge q) order index lits
    let g := (p.merge q).program.size
    let term := (MatrixWires.saved (p.merge q) Sum.inl i k).mul (MatrixWires.saved (p.merge
      q) Sum.inr k j)
    chartMatrixProductTerm n coordinates (coordinates + g) i.val j.val k.val imaginary
      (pairSnd table) =
      (if imaginary then term.2 else term.1).chartWord (chartSegmentCoordinate coordinates
        index) := by
  dsimp only
  let order := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
  let coord : ι ⊕ Fin (p.merge q).program.size → ℕ := chartSegmentCoordinate coordinates index
  have hfit (s : ι ⊕ Fin (p.merge q).program.size) : coord s < coordinates + (p.merge
    q).program.size := by
    rcases s with s | s
    · exact (hindex s).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left s.isLt _
  have hl (b : Bool) := chartMatrixSavedScalar_spec (p.merge q) order Sum.inl index
    coordinates 0 lits i k b (chartMatrixMergedOrder_left i k b)
  have hr (b : Bool) := chartMatrixSavedScalar_spec (p.merge q) order Sum.inr index
    coordinates (n * n * 2) lits k j b (chartMatrixMergedOrder_right k j b)
  unfold order at hl hr
  unfold coord at hfit
  cases imaginary <;> simp [chartMatrixProductTerm, hl, hr,
    chartBinaryWord_eq_expr _ _ hfit, MatrixWires.saved, ComplexWireExpr.mul]

end Sandwich
