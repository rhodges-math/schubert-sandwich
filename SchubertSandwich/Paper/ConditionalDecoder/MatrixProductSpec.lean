import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductEntrySpec
import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductTable

/-! # The ordered product circuit agrees with the geometry's shared matrix operations -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The product uses one expression for each real or imaginary output scalar. -/
def matrixProductExpressions {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (l : MatrixWireLabel n) : RationalWireExpr (ι ⊕ Fin (p.merge q).program.size) :=
  let A := MatrixWires.saved (p.merge q) Sum.inl
  let B := MatrixWires.saved (p.merge q) Sum.inr
  complexScalar l.2 ((A.product B) l.1.1 l.1.2)

/-- Validity follows from multiplication and addition of the saved real inputs. -/
theorem matrixProductExpressions_valid {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (D : Set ((ι ⊕ Fin (p.merge q).program.size) → ℝ)) (l : MatrixWireLabel n) :
    (matrixProductExpressions p q l).Valid D 4 := by
  rcases l with ⟨⟨i, j⟩, b⟩
  let A := MatrixWires.saved (p.merge q) Sum.inl
  let B := MatrixWires.saved (p.merge q) Sum.inr
  have h : ((A.product B) i j).Valid D 4 := by
    apply ComplexWireExpr.valid_sum _ (by decide)
    rintro _ hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact ComplexWireExpr.valid_mul ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
  cases b
  · exact h.1
  · exact h.2

/-- A saved-wire product does not recompile either operand when computing a new entry. -/
theorem matrixProductExpressions_cost {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (l : MatrixWireLabel n) : (matrixProductExpressions p q l).gates ≤ 8 * n + 2 := by
  rcases l with ⟨⟨i, j⟩, b⟩
  let A := MatrixWires.saved (p.merge q) Sum.inl
  let B := MatrixWires.saved (p.merge q) Sum.inr
  let z := (A.product B) i j
  have h := MatrixWireExpr.product_gates_of_wires A B (fun _ _ => rfl) (fun _ _ => rfl) i j
  change z.1.gates + z.2.gates = 8 * n + 2 at h
  change (complexScalar b z).gates ≤ _
  cases b <;> simp [complexScalar] <;> omega

/-- The ordered labelled product is the same next shared arithmetic stage. -/
def matrixProductOrdered {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) : MatrixWires ι n :=
  (p.merge q).nextOrdered (chartMatrixOrder n) (matrixProductExpressions p q)

/-- Arithmetic literals for the ordered product are given by its operand and entry literals. -/
def matrixProductOrderedLiterals {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (hp : RationalProgramLiterals p.program) (hq : RationalProgramLiterals q.program) :
    RationalProgramLiterals (matrixProductOrdered p q).program :=
  LabelledWires.nextOrderedLiterals (chartMatrixOrder n) _ _ (p.mergeLiterals q hp hq)

/-- The physical matrix compiler produces exactly the ordered arithmetic table. -/
theorem chartMatrixMultiply_spec {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (hp : RationalProgramLiterals p.program) (hq : RationalProgramLiterals q.program)
    (index : ι → ℕ) (coordinates : ℕ) (hindex : ∀ i, index i < coordinates) :
    chartMatrixMultiply n coordinates (chartWireTable p (chartMatrixOrder n) index hp)
      (chartWireTable q (chartMatrixOrder n) index hq) =
      chartWireTable (matrixProductOrdered p q) (chartMatrixOrder n) index
        (matrixProductOrderedLiterals p q hp hq) := by
  unfold chartMatrixMultiply
  rw [mergeChartWireTables_spec p q _ _ index coordinates hindex hp hq]
  let s := p.merge q
  let labels := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
  let lits := p.mergeLiterals q hp hq
  let joined := chartWireTable s labels index lits
  let extended := coordinates + s.program.size
  let coord : ι ⊕ Fin s.program.size → ℕ := chartSegmentCoordinate coordinates index
  have hcount : (pairFst (pairFst joined)).length = s.program.size := by
    unfold joined chartWireTable
    rw [pairFst_pair, chartProgramWord_count]
  dsimp only [joined, s, labels, lits] at hcount
  dsimp only
  rw [hcount]
  unfold orderedMatrixWord
  have hfit (l : ι ⊕ Fin s.program.size) : coord l < extended := by
    rcases l with l | l
    · exact (hindex l).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left l.isLt _
  rw [orderedBundleWord_spec (chartMatrixOrder n) (matrixProductExpressions p q) coord
    extended (8 * n + 2) 4 hfit Set.univ (matrixProductExpressions_valid p q Set.univ)
    (matrixProductExpressions_cost p q)]
  · exact extendChartWireTable_spec s labels (chartMatrixOrder n) index coordinates hindex lits
      (matrixProductExpressions p q)
  · intro i
    obtain ⟨⟨⟨a, b⟩, e⟩, rfl⟩ := (chartMatrixOrder n).surjective i
    rw [chartMatrixAddress_spec, Equiv.symm_apply_apply]
    exact chartMatrixProductEntry_spec p q index coordinates hindex lits a b e

/-- The ordered product evaluates to the same complex matrix product. -/
theorem matrixProductOrdered_eval {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) (x : ι → ℝ) :
    (matrixProductOrdered p q).matrix x = p.matrix x * q.matrix x := by
  let A := MatrixWires.saved (p.merge q) Sum.inl
  let B := MatrixWires.saved (p.merge q) Sum.inr
  have hmat : (matrixProductOrdered p q).matrix x =
      (A.product B).eval (Sum.elim x ((p.merge q).program.eval x)) := by
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · simpa only [matrixProductOrdered, MatrixWires.matrix, MatrixWireExpr.eval,
        ComplexWireExpr.eval,
        matrixProductExpressions, complexScalar, Bool.false_eq_true, ite_false, A, B] using
        LabelledWires.nextOrdered_value (chartMatrixOrder n) (p.merge q)
          (matrixProductExpressions p q) x ((i, j), false)
    · simpa only [matrixProductOrdered, MatrixWires.matrix, MatrixWireExpr.eval,
        ComplexWireExpr.eval,
        matrixProductExpressions, complexScalar, ite_true, A, B] using
        LabelledWires.nextOrdered_value (chartMatrixOrder n) (p.merge q)
          (matrixProductExpressions p q) x ((i, j), true)
  rw [hmat, MatrixWireExpr.eval_product, MatrixWires.saved_eval, MatrixWires.saved_eval]
  simp only [LabelledWires.merge_value, Sum.elim_inl, Sum.elim_inr]
  rfl

end Sandwich
