import SchubertSandwich.Paper.ConditionalDecoder.ChartWordFold
import SchubertSandwich.Paper.ConditionalDecoder.MatrixCompileLeaves

/-! # Exact matrix semantics and gate bounds for each ordered chart circuit -/

noncomputable section

namespace Sandwich

/-- Start a matrix circuit by compiling its real and imaginary labelled entries. -/
def MatrixCircuit.ofExpressions {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) : MatrixCircuit ι n :=
  ⟨matrixFromExpressions A, matrixFromExpressionsLiterals A⟩

/-- Each compiled matrix entry evaluates as prescribed. -/
theorem MatrixCircuit.ofExpressions_eval {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (x : ι → ℝ) :
    (MatrixCircuit.ofExpressions A).wires.matrix x = A.eval x :=
  matrixFromExpressions_eval A x

/-- The original entry bounds apply to the concrete row-marked circuit. -/
theorem MatrixCircuit.ofExpressions_size_le {ι : Type*} {n cap : ℕ} (A : MatrixWireExpr ι n)
    (hc : ∀ i j, (A i j).gates ≤ cap) :
    (MatrixCircuit.ofExpressions A).wires.program.size ≤ n * n * 2 * cap := by
  apply LabelledWires.ofOrderedExpr_size_le
  rintro ⟨⟨i, j⟩, b⟩
  have h := hc i j
  unfold ComplexWireExpr.gates at h
  cases b <;> simp <;> omega

/-- Valid scalar expressions give a valid matrix circuit. -/
theorem MatrixCircuit.ofExpressions_valid {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n)
    (D : Set (ι → ℝ)) (hD : ∀ i j, (A i j).Valid D 4) :
    (MatrixCircuit.ofExpressions A).wires.program.Valid D 4 := by
  apply LabelledWires.ofOrderedExpr_valid
  rintro ⟨⟨i, j⟩, b⟩
  cases b
  · exact (hD i j).1
  · exact (hD i j).2

/-- The saved-circuit product has the ordinary matrix value. -/
theorem MatrixCircuit.product_eval {ι : Type*} {n : ℕ} (p q : MatrixCircuit ι n) (x : ι → ℝ) :
    (p.product q).wires.matrix x = p.wires.matrix x * q.wires.matrix x :=
  matrixProductOrdered_eval p.wires q.wires x

/-- The right-to-left code fold uses the prescribed order of matrix multiplication. -/
theorem chartWordFold_eval {ι : Type*} {n : ℕ} (base : MatrixCircuit ι n)
    (fs : List (MatrixCircuit ι n)) (x : ι → ℝ) :
    (chartWordFold base fs).wires.matrix x = (fs.map (fun f => f.wires.matrix x)).prod *
      base.wires.matrix x := by
  induction fs with
  | nil => simp [chartWordFold]
  | cons f fs ih =>
    change (f.product (chartWordFold base fs)).wires.matrix x = _
    rw [MatrixCircuit.product_eval, ih, List.map_cons, List.prod_cons, mul_assoc]

end Sandwich
