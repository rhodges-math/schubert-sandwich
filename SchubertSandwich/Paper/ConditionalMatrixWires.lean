import SchubertSandwich.Paper.ConditionalMatrixWireExpressions
import SchubertSandwich.Paper.ConditionalLabelledWires

/-! # Successive matrix operations with shared rational wires -/

noncomputable section

namespace Sandwich

/-- A label for the real or imaginary part of one matrix entry. -/
abbrev MatrixWireLabel (n : ℕ) := (Fin n × Fin n) × Bool

/-- A program with saved real and imaginary outputs for all matrix entries. -/
abbrev MatrixWires (ι : Type*) (n : ℕ) := LabelledWires ι (MatrixWireLabel n)

namespace MatrixWires

private def parts {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (l : MatrixWireLabel n) :
    RationalWireExpr ι := if l.2 then (A l.1.1 l.1.2).2 else (A l.1.1 l.1.2).1

/-- Read the saved complex matrix. -/
def matrix {ι : Type*} {n : ℕ} (p : MatrixWires ι n) (x : ι → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟨p.value x ((i, j), false), p.value x ((i, j), true)⟩

/-- Use a labelled program's entries as wire expressions in a next stage. -/
def saved {ι κ : Type*} {n : ℕ} (p : LabelledWires ι κ) (labels : MatrixWireLabel n → κ) :
    MatrixWireExpr (ι ⊕ Fin p.program.size) n := fun i j =>
  (.wire (p.output (labels ((i, j), false))), .wire (p.output (labels ((i, j), true))))

/-- A saved matrix reads the labelled outputs of the preceding stage. -/
theorem saved_eval {ι κ : Type*} {n : ℕ} (p : LabelledWires ι κ) (labels : MatrixWireLabel n → κ)
    (x : ι → ℝ) : (saved p labels).eval (Sum.elim x (p.program.eval x)) = fun i j =>
      ⟨p.value x (labels ((i, j), false)), p.value x (labels ((i, j), true))⟩ := rfl

/-- Compiling all entries establishes a first matrix stage. -/
def ofMatrix {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) : MatrixWires ι n :=
  LabelledWires.ofExpr (parts A)

/-- The compiled entries give the prescribed matrix. -/
theorem ofMatrix_eval {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (x : ι → ℝ) :
    (ofMatrix A).matrix x = A.eval x := by
  ext i j
  simp [ofMatrix, matrix, LabelledWires.ofExpr_value, parts, MatrixWireExpr.eval,
    ComplexWireExpr.eval]

private theorem matrixWireLabel_card (n : ℕ) : Fintype.card (MatrixWireLabel n) = 2 * (n * n) := by
  simp [MatrixWireLabel, mul_comm]

private theorem realParts_gates_le {ι : Type*} {n : ℕ} {A : MatrixWireExpr ι n} {B : ℕ}
    (h : ∀ i j, (A i j).gates ≤ B) (l : MatrixWireLabel n) : (parts A l).gates ≤ B := by
  obtain ⟨⟨i, j⟩, e⟩ := l
  have h' := h i j
  change (A i j).1.gates + (A i j).2.gates ≤ B at h'
  cases e <;> simp only [parts, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem parts_valid {ι : Type*} {n : ℕ} {A : MatrixWireExpr ι n}
    {D : Set (ι → ℝ)} {B : ℕ} (h : ∀ i j, (A i j).Valid D B) :
    ∀ l : MatrixWireLabel n, (parts A l).Valid D B := by
  rintro ⟨⟨i, j⟩, e⟩
  cases e
  · exact (h i j).1
  · exact (h i j).2

/-- The gate count is the number of real outputs times an entry-cost bound. -/
theorem ofMatrix_size_le {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) {B : ℕ}
    (h : ∀ i j, (A i j).gates ≤ B) : (ofMatrix A).program.size ≤ 2 * (n * n) * B := by
  unfold ofMatrix
  rw [← matrixWireLabel_card]
  exact LabelledWires.ofExpr_size_le _ (realParts_gates_le h)

/-- Valid expressions for all entries give a valid first matrix stage. -/
theorem ofMatrix_valid {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n)
    {D : Set (ι → ℝ)} {B : ℕ} (h : ∀ i j, (A i j).Valid D B) :
    (ofMatrix A).program.Valid D B :=
  LabelledWires.ofExpr_valid _ (parts_valid h)

private def nextMatrix {ι κ : Type*} {n : ℕ} (p : LabelledWires ι κ)
    (A : MatrixWireExpr (ι ⊕ Fin p.program.size) n) : MatrixWires ι n := p.next (parts A)

private theorem nextMatrix_eval {ι κ : Type*} {n : ℕ} (p : LabelledWires ι κ)
    (A : MatrixWireExpr (ι ⊕ Fin p.program.size) n) (x : ι → ℝ) :
    (nextMatrix p A).matrix x = A.eval (Sum.elim x (p.program.eval x)) := by
  ext i j
  simp [nextMatrix, matrix, LabelledWires.next_value, parts, MatrixWireExpr.eval,
    ComplexWireExpr.eval]

private theorem nextMatrix_size_le {ι κ : Type*} {n : ℕ} (p : LabelledWires ι κ)
    (A : MatrixWireExpr (ι ⊕ Fin p.program.size) n) {B : ℕ} (h : ∀ i j, (A i j).gates ≤ B) :
    (nextMatrix p A).program.size ≤ p.program.size + 2 * (n * n) * B := by
  unfold nextMatrix
  rw [← matrixWireLabel_card]
  exact LabelledWires.next_size_le _ _ (realParts_gates_le h)

private theorem nextMatrix_valid {ι κ : Type*} {n : ℕ} (p : LabelledWires ι κ)
    (A : MatrixWireExpr (ι ⊕ Fin p.program.size) n) {D : Set (ι → ℝ)} {B : ℕ}
    (hp : p.program.Valid D B)
    (h : ∀ i j, (A i j).Valid ((fun x => Sum.elim x (p.program.eval x)) '' D) B) :
    (nextMatrix p A).program.Valid D B := p.next_valid _ hp (parts_valid h)

private def productExpr {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) :
    MatrixWireExpr (ι ⊕ Fin (p.merge q).program.size) n :=
  MatrixWireExpr.product (saved (p.merge q) Sum.inl) (saved (p.merge q) Sum.inr)

/-- Multiply two matrix programs using their entries as shared wires. -/
def product {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) : MatrixWires ι n :=
  nextMatrix (p.merge q) (productExpr p q)

/-- The multiplication stage evaluates to the complex matrix product. -/
theorem product_eval {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) (x : ι → ℝ) :
    (p.product q).matrix x = p.matrix x * q.matrix x := by
  rw [product, nextMatrix_eval, productExpr, MatrixWireExpr.eval_product]
  rw [saved_eval, saved_eval]
  simp only [LabelledWires.merge_value, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- A matrix product adds a cubic number of real gates to the two programs. -/
theorem product_size_le {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) :
    (p.product q).program.size ≤ p.program.size + q.program.size + 2 * (n * n) * (8 * n + 2) := by
  unfold product
  rw [← LabelledWires.merge_size]
  apply nextMatrix_size_le
  intro i j
  unfold productExpr
  exact (MatrixWireExpr.product_gates_of_wires _ _ (fun _ _ => rfl) (fun _ _ => rfl) i j).le

/-- Matrix multiplication adds only zero literals and division-free arithmetic. -/
theorem product_valid {ι : Type*} {n : ℕ} (p q : MatrixWires ι n) {D : Set (ι → ℝ)} {B : ℕ}
    (hB : 1 ≤ B) (hp : p.program.Valid D B) (hq : q.program.Valid D B) :
    (p.product q).program.Valid D B := by
  apply nextMatrix_valid _ _ (p.merge_valid q hp hq)
  intro i j
  unfold productExpr MatrixWireExpr.product
  apply ComplexWireExpr.valid_sum _ hB
  intro a ha
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
  exact ComplexWireExpr.valid_mul ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

/-- Adjoining a saved matrix transposes its labels and negates the imaginary wires. -/
def adjoint {ι : Type*} {n : ℕ} (p : MatrixWires ι n) : MatrixWires ι n :=
  nextMatrix p (saved p id).adjoint

/-- The conjugate transpose stage computes the ordinary complex adjoint. -/
theorem adjoint_eval {ι : Type*} {n : ℕ} (p : MatrixWires ι n) (x : ι → ℝ) :
    p.adjoint.matrix x = star (p.matrix x) := by
  rw [adjoint, nextMatrix_eval, MatrixWireExpr.eval_adjoint]
  rfl

/-- Adjoining a matrix adds at most two gates for each real output. -/
theorem adjoint_size_le {ι : Type*} {n : ℕ} (p : MatrixWires ι n) :
    p.adjoint.program.size ≤ p.program.size + 2 * (n * n) * 2 :=
  nextMatrix_size_le _ _ (fun _ _ => le_rfl)

/-- The conjugation stage adds only literal zero and subtraction. -/
theorem adjoint_valid {ι : Type*} {n : ℕ} (p : MatrixWires ι n) {D : Set (ι → ℝ)} {B : ℕ}
    (hB : 1 ≤ B) (hp : p.program.Valid D B) : p.adjoint.program.Valid D B := by
  apply nextMatrix_valid _ _ hp
  intro i j
  have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size = 1 := by decide
  exact ⟨trivial, by simpa only [RationalWireExpr.Valid, hz] using hB, trivial⟩

end MatrixWires

end Sandwich
