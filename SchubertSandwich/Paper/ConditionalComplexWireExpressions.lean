import SchubertSandwich.Paper.ConditionalRationalExpressions
import Mathlib.Basic.Complex.Basic

/-! # Complex arithmetic expressed in real rational gates -/

noncomputable section

namespace Sandwich

/-- A complex expression comprises its real and imaginary wire expressions. -/
abbrev ComplexWireExpr (ι : Type*) := RationalWireExpr ι × RationalWireExpr ι

namespace ComplexWireExpr

/-- Evaluate the two real expressions as a complex number. -/
def eval {ι : Type*} (z : ComplexWireExpr ι) (x : ι → ℝ) : ℂ :=
  ⟨z.1.eval x, z.2.eval x⟩

/-- Count the total number of real gates in both components. -/
def gates {ι : Type*} (z : ComplexWireExpr ι) : ℕ := z.1.gates + z.2.gates

/-- Both real components satisfy the same domain and literal-width bounds. -/
def Valid {ι : Type*} (z : ComplexWireExpr ι) (D : Set (ι → ℝ)) (B : ℕ) : Prop :=
  z.1.Valid D B ∧ z.2.Valid D B

/-- A real rational literal is a complex expression with zero imaginary part. -/
def real {ι : Type*} (c : ℚ) : ComplexWireExpr ι := (.literal c, .literal 0)

/-- Componentwise addition of complex wire expressions. -/
def add {ι : Type*} (a b : ComplexWireExpr ι) : ComplexWireExpr ι :=
  (.add a.1 b.1, .add a.2 b.2)

/-- Complex multiplication via the four real scalar products. -/
def mul {ι : Type*} (a b : ComplexWireExpr ι) : ComplexWireExpr ι :=
  (.sub (.mul a.1 b.1) (.mul a.2 b.2), .add (.mul a.1 b.2) (.mul a.2 b.1))

/-- Complex conjugation negates the imaginary part. -/
def conj {ι : Type*} (a : ComplexWireExpr ι) : ComplexWireExpr ι :=
  (a.1, .sub (.literal 0) a.2)

/-- A rational literal evaluates to the corresponding complex real number. -/
theorem eval_real {ι : Type*} (c : ℚ) (x : ι → ℝ) :
    (real c : ComplexWireExpr ι).eval x = ((c : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [real, eval, RationalWireExpr.eval]

/-- Addition of expressions computes complex addition. -/
theorem eval_add {ι : Type*} (a b : ComplexWireExpr ι) (x : ι → ℝ) :
    (a.add b).eval x = a.eval x + b.eval x := rfl

/-- Multiplication of expressions computes complex multiplication. -/
theorem eval_mul {ι : Type*} (a b : ComplexWireExpr ι) (x : ι → ℝ) :
    (a.mul b).eval x = a.eval x * b.eval x := rfl

/-- Complex addition has two more gates than its operands. -/
theorem gates_add {ι : Type*} (a b : ComplexWireExpr ι) :
    (a.add b).gates = a.gates + b.gates + 2 := by
  simp only [gates, add, RationalWireExpr.gates]
  omega

/-- Complex multiplication uses each component twice and six arithmetic gates. -/
theorem gates_mul {ι : Type*} (a b : ComplexWireExpr ι) :
    (a.mul b).gates = 2 * (a.gates + b.gates) + 6 := by
  simp only [gates, mul, RationalWireExpr.gates]
  omega

/-- Adding two admissible expressions preserves admissibility. -/
theorem valid_add {ι : Type*} {a b : ComplexWireExpr ι} {D : Set (ι → ℝ)} {B : ℕ}
    (ha : a.Valid D B) (hb : b.Valid D B) : (a.add b).Valid D B :=
  ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩

/-- Multiplying two admissible expressions preserves admissibility. -/
theorem valid_mul {ι : Type*} {a b : ComplexWireExpr ι} {D : Set (ι → ℝ)} {B : ℕ}
    (ha : a.Valid D B) (hb : b.Valid D B) : (a.mul b).Valid D B :=
  ⟨⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩, ⟨⟨ha.1, hb.2⟩, ⟨ha.2, hb.1⟩⟩⟩

/-- The imaginary sign change computes complex conjugation. -/
theorem eval_conj {ι : Type*} (a : ComplexWireExpr ι) (x : ι → ℝ) :
    a.conj.eval x = star (a.eval x) := by
  apply Complex.ext <;> simp [conj, eval, RationalWireExpr.eval]

/-- Fold a finite list of complex expressions using real arithmetic gates. -/
def sum {ι : Type*} : List (ComplexWireExpr ι) → ComplexWireExpr ι
  | [] => real 0
  | a :: as => a.add (sum as)

/-- Evaluating a finite expression sum gives the sum of the complex values. -/
theorem eval_sum {ι : Type*} (as : List (ComplexWireExpr ι)) (x : ι → ℝ) :
    (sum as).eval x = (as.map fun a => a.eval x).sum := by
  induction as with
  | nil => simp [sum, eval_real]
  | cons a as ih => simp [sum, eval_add, ih]

/-- The finite accumulator adds two gates at each step and two for its initial zero. -/
theorem gates_sum {ι : Type*} (as : List (ComplexWireExpr ι)) :
    (sum as).gates = (as.map gates).sum + 2 * (as.length + 1) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [sum, gates_add, List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- The finite accumulator remains valid when its summands are valid and the literal zero fits. -/
theorem valid_sum {ι : Type*} (as : List (ComplexWireExpr ι)) {D : Set (ι → ℝ)} {B : ℕ}
    (hB : 1 ≤ B) (h : ∀ a ∈ as, a.Valid D B) : (sum as).Valid D B := by
  induction as with
  | nil =>
    have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size = 1 := by decide
    simpa only [sum, real, Valid, RationalWireExpr.Valid, hz] using And.intro hB hB
  | cons a as ih =>
    exact valid_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end ComplexWireExpr

end Sandwich
