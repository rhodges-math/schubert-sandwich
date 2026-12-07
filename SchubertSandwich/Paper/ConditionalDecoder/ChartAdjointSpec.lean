import SchubertSandwich.Paper.ConditionalDecoder.ChartAdjointTable

/-! # Exact serialization of the saved conjugate transpose -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The ordered adjoint changes the labels and the signs of the saved imaginary entries. -/
def matrixAdjointExpressions {ι : Type*} {n : ℕ} (p : MatrixWires ι n) :
    MatrixWireExpr (ι ⊕ Fin p.program.size) n :=
  (MatrixWires.saved p id).adjoint

/-- The canonical output scalars of the adjoint. -/
def matrixAdjointScalar {ι : Type*} {n : ℕ} (p : MatrixWires ι n) (l : MatrixWireLabel n) :
    RationalWireExpr (ι ⊕ Fin p.program.size) :=
  if l.2 then (matrixAdjointExpressions p l.1.1 l.1.2).2 else (matrixAdjointExpressions p
    l.1.1 l.1.2).1

/-- The adjoint's ordered circuit uses the same real scalar labels as its input. -/
def matrixAdjointOrdered {ι : Type*} {n : ℕ} (p : MatrixWires ι n) : MatrixWires ι n :=
  p.nextOrdered (chartMatrixOrder n) (matrixAdjointScalar p)

/-- The adjoint introduces just the zeros used in the imaginary sign changes. -/
def matrixAdjointOrderedLiterals {ι : Type*} {n : ℕ} (p : MatrixWires ι n)
    (lits : RationalProgramLiterals p.program) : RationalProgramLiterals (matrixAdjointOrdered
      p).program :=
  LabelledWires.nextOrderedLiterals (chartMatrixOrder n) p _ lits

/-- The physical conjugate transpose produces the same table and published references. -/
theorem chartAdjointTable_spec {ι : Type*} {n : ℕ} (p : MatrixWires ι n)
    (lits : RationalProgramLiterals p.program) (index : ι → ℕ) (coordinates : ℕ)
    (hindex : ∀ i, index i < coordinates) :
    chartAdjointTable n coordinates (chartWireTable p (chartMatrixOrder n) index lits) =
      chartWireTable (matrixAdjointOrdered p) (chartMatrixOrder n) index
        (matrixAdjointOrderedLiterals p lits) := by
  let order := chartMatrixOrder n
  let old := chartWireTable p order index lits
  let ext := coordinates + p.program.size
  let coord : ι ⊕ Fin p.program.size → ℕ := chartSegmentCoordinate coordinates index
  have hfit (v : ι ⊕ Fin p.program.size) : coord v < ext := by
    cases v with
    | inl i => exact (hindex i).trans_le (Nat.le_add_right _ _)
    | inr i => exact Nat.add_lt_add_left i.isLt _
  have hsize : (pairFst (pairFst old)).length = p.program.size := by
    unfold old chartWireTable
    rw [pairFst_pair, chartProgramWord_count]
  let e := matrixAdjointExpressions p
  let entry (i j : ℕ) (b : Bool) :=
    let word := chartMatrixSavedScalar n coordinates 0 j i b (pairSnd old)
    if b then chartBinaryWord ext .sub (chartLiteralWord (chartRationalWord 0)) word else word
  have hentry (i j : Fin n) (b : Bool) :
      entry i.val j.val b = (if b then (e i j).2 else (e i j).1).chartWord coord := by
    have horder : (order ((j, i), b)).val = chartMatrixSaveIndex n 0 j.val i.val b := by
      unfold order
      rw [chartMatrixOrder_apply]
      simp [chartMatrixSaveIndex]
    have hin := chartMatrixSavedScalar_spec p order id index coordinates 0 lits j i b horder
    unfold entry old e
    cases b
    · exact hin
    · change chartBinaryWord ext .sub (chartLiteralWord (chartRationalWord 0))
        (chartMatrixSavedScalar n coordinates 0 j.val i.val true
          (pairSnd (chartWireTable p order index lits))) = _
      rw [hin, chartLiteralWord_eq_expr 0 coord, chartBinaryWord_eq_expr _ _ hfit]
      rfl
  have valid (i j : Fin n) : (e i j).Valid Set.univ 4 :=
    ⟨trivial, (by decide : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4), trivial⟩
  have cost (i j : Fin n) : (e i j).gates ≤ 2 := le_rfl
  unfold chartAdjointTable
  rw [hsize]
  change extendChartWireTable coordinates old (orderedMatrixWord n ext 2 entry) = _
  rw [orderedMatrixWord_spec e Set.univ coord ext 2 hfit valid cost entry hentry]
  exact extendChartWireTable_spec p order order index coordinates hindex lits
    (matrixAdjointScalar p)

/-- A conjugate transpose costs at most a zero literal and one subtraction per scalar. -/
theorem matrixAdjointOrdered_size_le {ι : Type*} {n : ℕ} (p : MatrixWires ι n) :
    (matrixAdjointOrdered p).program.size ≤ p.program.size + n * n * 2 * 2 := by
  apply LabelledWires.nextOrdered_size_le
  rintro ⟨⟨i, j⟩, b⟩
  cases b
  · exact Nat.zero_le _
  · exact le_rfl

/-- The ordered sign change has the same literal width and creates no denominators. -/
theorem matrixAdjointOrdered_valid {ι : Type*} {n : ℕ} (p : MatrixWires ι n) (D : Set (ι → ℝ))
    (hp : p.program.Valid D 4) : (matrixAdjointOrdered p).program.Valid D 4 := by
  apply LabelledWires.nextOrdered_valid _ _ _ hp
  rintro ⟨⟨i, j⟩, b⟩
  cases b
  · trivial
  · exact ⟨(by decide : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4), trivial⟩

/-- The ordered adjoint is the conjugate transpose of the original saved matrix. -/
theorem matrixAdjointOrdered_eval {ι : Type*} {n : ℕ} (p : MatrixWires ι n) (x : ι → ℝ) :
    (matrixAdjointOrdered p).matrix x = star (p.matrix x) := by
  let y := Sum.elim x (p.program.eval x)
  have hA : (matrixAdjointOrdered p).matrix x = (matrixAdjointExpressions p).eval y := by
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · exact LabelledWires.nextOrdered_value _ p (matrixAdjointScalar p) x ((i, j), false)
    · exact LabelledWires.nextOrdered_value _ p (matrixAdjointScalar p) x ((i, j), true)
  rw [hA, matrixAdjointExpressions, MatrixWireExpr.eval_adjoint]
  rfl

end Sandwich
