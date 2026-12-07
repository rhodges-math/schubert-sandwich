import SchubertSandwich.Paper.ConditionalExpressionCompile
import Mathlib.Algebra.BigOperators.Fin

/-! # Emitting a finite bundle of expressions over shared input wires -/

noncomputable section

namespace Sandwich

/-- A program with one output reference per entry of a finite bundle. -/
structure WireBundle (ι : Type*) (count : ℕ) where
  /-- The gates for the whole bundle. -/
  program : TargetRationalProgram ι
  /-- The index of each coordinate or saved gate used as an output. -/
  output : Fin count → ι ⊕ Fin program.size

namespace WireBundle

/-- Read one designated output on a wire assignment. -/
def value {ι : Type*} {count : ℕ} (b : WireBundle ι count) (x : ι → ℝ) (i : Fin count) : ℝ :=
  Sum.elim x (b.program.eval x) (b.output i)

private def empty (ι : Type*) : WireBundle ι 0 :=
  ⟨⟨0, fun i => Fin.elim0 i⟩, Fin.elim0⟩

private def prepend {ι : Type*} {k : ℕ} (a : CompiledWire ι) (b : WireBundle ι k) :
    WireBundle ι (k + 1) :=
  let q := b.program.renameVariables (Sum.inl : ι → ι ⊕ Fin a.program.size)
  ⟨a.program.append q, Fin.cases (Sum.map id (a.program.firstGate q) a.output)
    (fun i => Sum.map id (a.program.lastGate q) (b.output i))⟩

private theorem prepend_value_zero {ι : Type*} {k : ℕ} (a : CompiledWire ι) (b : WireBundle ι k)
    (x : ι → ℝ) : (prepend a b).value x 0 = a.value x := by
  unfold value prepend CompiledWire.value
  simp only [Fin.cases_zero]
  cases a.output with
  | inl i => rfl
  | inr i => exact (a.program.append_eval (b.program.renameVariables Sum.inl) x).1 i

private theorem prepend_value_succ {ι : Type*} {k : ℕ} (a : CompiledWire ι) (b : WireBundle ι k)
    (x : ι → ℝ) (i : Fin k) : (prepend a b).value x i.succ = b.value x i := by
  unfold value prepend
  simp only [Fin.cases_succ]
  cases b.output i with
  | inl j => rfl
  | inr j =>
    let q := b.program.renameVariables (Sum.inl : ι → ι ⊕ Fin a.program.size)
    exact ((a.program.append_eval q x).2 j).trans
      (b.program.eval_renameVariables Sum.inl (Sum.elim x (a.program.eval x)) j)

private theorem prepend_valid {ι : Type*} {k : ℕ} (a : CompiledWire ι) (b : WireBundle ι k)
    {D : Set (ι → ℝ)} {B : ℕ} (ha : a.program.Valid D B) (hb : b.program.Valid D B) :
    (prepend a b).program.Valid D B := by
  apply a.program.append_valid _ D ha
  apply b.program.valid_renameVariables Sum.inl hb
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Compile each expression over the same input wires. -/
def compile {ι : Type*} : {k : ℕ} → (Fin k → RationalWireExpr ι) → WireBundle ι k
  | 0, _ => empty ι
  | _ + 1, e => prepend (e 0).compile (compile fun i => e i.succ)

/-- The number of gates is the sum of the exact individual expression costs. -/
theorem compile_size {ι : Type*} {k : ℕ} (e : Fin k → RationalWireExpr ι) :
    (compile e).program.size = ∑ i, (e i).gates := by
  induction k with
  | zero => simp [compile, empty]
  | succ k ih =>
    change (e 0).compile.program.size + (compile fun i : Fin k => e i.succ).program.size = _
    rw [(e 0).compile_size, ih, Fin.sum_univ_succ]

/-- The compiled bundle evaluates to the requested expressions at every entry. -/
theorem compile_value {ι : Type*} {k : ℕ} (e : Fin k → RationalWireExpr ι)
    (x : ι → ℝ) (i : Fin k) : (compile e).value x i = (e i).eval x := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (prepend_value_zero (e 0).compile _ x).trans ((e 0).compile_value x)
    · exact (prepend_value_succ (e 0).compile _ x j).trans (ih _ j)

/-- The bundle preserves the common validity bounds of all its expressions. -/
theorem compile_valid {ι : Type*} {k : ℕ} (e : Fin k → RationalWireExpr ι)
    {D : Set (ι → ℝ)} {B : ℕ} (h : ∀ i, (e i).Valid D B) : (compile e).program.Valid D B := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    exact prepend_valid (e 0).compile _
      ((e 0).compile_valid (h 0)) (ih _ (fun j => h j.succ))

/-- An output produced by a gate in its own expression stays a gate after bundling. -/
theorem compile_output_isGate {ι : Type*} {k : ℕ} (e : Fin k → RationalWireExpr ι)
    (h : ∀ i, ∃ j, (e i).compile.output = Sum.inr j) (i : Fin k) :
    ∃ j, (compile e).output i = Sum.inr j := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · obtain ⟨j, hj⟩ := h 0
      simp only [compile, prepend, Fin.cases_zero, hj, Sum.map_inr]
      exact ⟨_, rfl⟩
    · obtain ⟨j, hj⟩ := ih (fun i : Fin k => e i.succ) (fun i => h i.succ) i
      simp only [compile, prepend, Fin.cases_succ, hj, Sum.map_inr]
      exact ⟨_, rfl⟩

end WireBundle

end Sandwich
