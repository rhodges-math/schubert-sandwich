import SchubertSandwich.Paper.ConditionalDecoder.ChartPrimitiveWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartMatrixLabels
import SchubertSandwich.Paper.ConditionalDecoder.ChartPublishedWire

/-! # Read matrix operands through the output descriptor table -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- A known scalar component at a given matrix offset in a combined table. -/
def chartMatrixSaveIndex (n offset row col : ℕ) (imaginary : Bool) : ℕ :=
  offset + ((if imaginary then 1 else 0) + 2 * (col + n * row))

/-- The saved-component index is a unary operation on bounded matrix fields. -/
theorem chartMatrixSaveIndex_unary {N O I J : List Bool → ℕ} (hn : UnaryFn N) (ho : UnaryFn O)
    (hi : UnaryFn I) (hj : UnaryFn J) (imaginary : Bool) :
    UnaryFn (fun x => chartMatrixSaveIndex (N x) (O x) (I x) (J x) imaginary) :=
  ho.add ((UnaryFn.const (if imaginary then 1 else 0)).add
    ((UnaryFn.const 2).mul (hj.add (hn.mul hi))))

/-- A previously published scalar is copied as an input coordinate of the next stage. -/
def chartMatrixSavedScalar (n coordinates offset row col : ℕ) (imaginary : Bool) (wires
    : List Bool) :
    List Bool :=
  chartVariableWord (chartPublishedWireIndex coordinates
    (bitstringListAt wires (chartMatrixSaveIndex n offset row col imaginary)))

/-- Reading the saved output chosen by those unary fields takes polynomial time. -/
theorem chartMatrixSavedScalar_mem_FP {N O I J : List Bool → ℕ} {C W : List Bool → List Bool}
    (hn : UnaryFn N) (ho : UnaryFn O) (hi : UnaryFn I) (hj : UnaryFn J)
    (hc : C ∈ FP) (hw : W ∈ FP) (imaginary : Bool) :
    (fun x => chartMatrixSavedScalar (N x) (Nat.fromBitsLE (C x)) (O x) (I x) (J x)
      imaginary (W x)) ∈ FP :=
  chartSavedExpression_mem_FP hc hw (chartMatrixSaveIndex_unary hn ho hi hj imaginary)

/-- A table ordered by an arbitrary label map yields the designated matrix wire by address. -/
theorem chartMatrixSavedScalar_spec {ι κ : Type*} {n m : ℕ} (p : LabelledWires ι κ)
    (order : κ ≃ Fin m) (labels : MatrixWireLabel n → κ) (index : ι → ℕ) (coordinates offset : ℕ)
    (lits : RationalProgramLiterals p.program) (i j : Fin n) (imaginary : Bool)
    (horder : (order (labels ((i, j), imaginary))).val =
      chartMatrixSaveIndex n offset i.val j.val imaginary) :
    chartMatrixSavedScalar n coordinates offset i.val j.val imaginary
      (pairSnd (chartWireTable p order index lits)) =
      (RationalWireExpr.wire (p.output (labels ((i, j), imaginary)))).chartWord
        (chartSegmentCoordinate coordinates index) := by
  unfold chartMatrixSavedScalar
  rw [← horder, chartWireTable_read, chartPublishedWireIndex_spec, chartVariableWord_eq_expr]

end Sandwich
