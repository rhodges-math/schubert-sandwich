import SchubertSandwich.Paper.ConditionalDecoder.ChartWordRun
import SchubertSandwich.Paper.ConditionalDecoder.ChartContextFoldSpec
import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductSpec

/-! # Fold the chart's matrix factors with a polynomial work bound -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The chart word keeps a shared matrix and its literal descriptors at each stage. -/
structure MatrixCircuit (ι : Type*) (n : ℕ) where
  /-- The shared chart arithmetic. -/
  wires : MatrixWires ι n
  /-- Numerators and denominators of its circuit constants. -/
  literals : RationalProgramLiterals wires.program

/-- Multiply two circuits without duplicating their gates within each output. -/
def MatrixCircuit.product {ι : Type*} {n : ℕ} (a b : MatrixCircuit ι n) : MatrixCircuit ι n :=
  ⟨matrixProductOrdered a.wires b.wires, matrixProductOrderedLiterals a.wires b.wires a.literals
    b.literals⟩

/-- Encode a saved matrix in row-major order. -/
def MatrixCircuit.code {ι : Type*} {n : ℕ} (q : MatrixCircuit ι n) (address : ι → ℕ) : List Bool :=
  chartWireTable q.wires (chartMatrixOrder n) address q.literals

/-- An exact matrix list uses one ordered multiplication stage for each factor, from right to
left. -/
def chartWordFold {ι : Type*} {n : ℕ} (base : MatrixCircuit ι n) (fs : List (MatrixCircuit ι n)) :
    MatrixCircuit ι n :=
  fs.foldr MatrixCircuit.product base

private theorem chartWordFold_code {ι : Type*} {n : ℕ} (base : MatrixCircuit ι n)
    (index : ι → ℕ) (coordinates : ℕ) (hindex : ∀ i, index i < coordinates)
    (fs : List (MatrixCircuit ι n)) :
    (fs.map (fun a => a.code index)).foldr
      (chartWordCombine (pair (List.replicate n true) (List.replicate coordinates true)))
        (base.code index) =
      (chartWordFold base fs).code index := by
  induction fs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, ih, chartWordCombine, pairFst_pair, pairSnd_pair,
      List.length_replicate]
    exact chartMatrixMultiply_spec a.wires (chartWordFold base as).wires
      a.literals (chartWordFold base as).literals index coordinates hindex

/-- The shared multiplication adds the counted real gates and preserves the literal-width bound. -/
theorem MatrixCircuit.product_valid {ι : Type*} {n : ℕ} (p q : MatrixCircuit ι n)
    (D : Set (ι → ℝ)) (hp : p.wires.program.Valid D 4) (hq : q.wires.program.Valid D 4) :
    (p.product q).wires.program.Valid D 4 :=
  LabelledWires.nextOrdered_valid (chartMatrixOrder n) _ _
    (p.wires.merge_valid q.wires hp hq) (matrixProductExpressions_valid p.wires q.wires _)

/-- The product size is the sum of both operands and one bound per scalar. -/
theorem MatrixCircuit.product_size_le {ι : Type*} {n : ℕ} (p q : MatrixCircuit ι n) :
    (p.product q).wires.program.size ≤ p.wires.program.size + q.wires.program.size + n * n * 2 *
      (8 * n + 2) :=
  LabelledWires.nextOrdered_size_le (chartMatrixOrder n) _ _ (matrixProductExpressions_cost
    p.wires q.wires)

/-- The typed matrix word uses exactly the bounded suffix recurrence. -/
theorem chartWordFold_size_le {ι : Type*} {n : ℕ} (base : MatrixCircuit ι n)
    (fs : List (MatrixCircuit ι n)) (hbase : base.wires.program.size ≤ (n * n * 2) * 2)
    (hfs : ∀ F ∈ fs, F.wires.program.size ≤ (n * n * 2) * 64) :
    (chartWordFold base fs).wires.program.size ≤ n * n * 2 * chartWordGateBudget n fs.length := by
  induction fs with
  | nil => simpa [chartWordFold, chartWordGateBudget] using hbase
  | cons F fs ih =>
    have hf := hfs F List.mem_cons_self
    have hrest := ih (fun G hg => hfs G (List.mem_cons_of_mem _ hg))
    change (F.product (chartWordFold base fs)).wires.program.size ≤ _
    have hprod := F.product_size_le (chartWordFold base fs)
    have asSum : n * n * 2 * chartWordGateBudget n (F :: fs).length =
        n * n * 2 * 64 + n * n * 2 * chartWordGateBudget n fs.length + n * n * 2 * (8 * n + 2) := by
      simp only [List.length_cons, chartWordGateBudget]
      ring
    rw [asSum]
    omega

/-- Every intermediate circuit preserves its valid rational denominators. -/
theorem chartWordFold_valid {ι : Type*} {n : ℕ} (base : MatrixCircuit ι n)
    (fs : List (MatrixCircuit ι n)) (D : Set (ι → ℝ))
    (hbase : base.wires.program.Valid D 4)
    (hfs : ∀ F ∈ fs, F.wires.program.Valid D 4) :
    (chartWordFold base fs).wires.program.Valid D 4 := by
  induction fs with
  | nil => exact hbase
  | cons F fs ih =>
    exact F.product_valid (chartWordFold base fs) D (hfs F List.mem_cons_self)
      (ih fun G hg => hfs G (List.mem_cons_of_mem _ hg))

/-- The polynomial-time fold agrees with the symbolic circuit on every valid input factor list. -/
theorem chartWordRun_spec {ι : Type*} {n : ℕ} (base : MatrixCircuit ι n) (fs : List
    (MatrixCircuit ι n))
    (D : Set (ι → ℝ)) (index : ι → ℕ) (coordinates : ℕ) (hindex : ∀ i, index i < coordinates)
    (hbase : base.wires.program.Valid D 4) (hb : base.wires.program.size ≤ n * n * 2 * 2)
    (hvalid : ∀ F ∈ fs, F.wires.program.Valid D 4)
    (hsize : ∀ F ∈ fs, F.wires.program.size ≤ n * n * 2 * 64) :
    chartWordRun n coordinates fs.length (base.code index) (bitstringListCode (fs.map (fun F =>
      F.code index))) =
      (chartWordFold base fs).code index := by
  unfold chartWordRun
  rw [chartContextRun_eq_foldr, chartWordFold_code base index coordinates hindex]
  intro skipped _
  rw [← List.map_drop, chartWordFold_code base index coordinates hindex, List.length_replicate]
  let H := chartWordFold base (fs.drop skipped)
  let outputs := n * n * 2
  let gates := chartWordGateBudget n fs.length
  let w := chartBundleFieldWidth coordinates outputs gates 4
  have hsuffix : chartWordGateBudget n (fs.drop skipped).length ≤ gates := by
    unfold gates chartWordGateBudget
    rw [List.length_drop]
    gcongr
    exact Nat.sub_le _ _
  have hn : H.wires.program.size ≤ outputs * gates :=
    (chartWordFold_size_le base _ hb (fun F hf => hsize F (List.mem_of_mem_drop hf))).trans
      (Nat.mul_le_mul_left _ hsuffix)
  have hv := chartWordFold_valid base (fs.drop skipped) D hbase (fun F hf => hvalid F
    (List.mem_of_mem_drop hf))
  change (H.code index).length ≤ chartBundleBudget coordinates outputs gates 4
  have hlen (j : ℕ) : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
  have table := chartWireTable_length_le H.wires (chartMatrixOrder n) index H.literals w
    (fun i => (hlen _).trans ((hindex i).le.trans (by dsimp [w, chartBundleFieldWidth]; omega)))
    ((hlen _).trans (hn.trans (by dsimp [w, chartBundleFieldWidth]; omega)))
    (fun i r hr => ((H.literals.fits hv i r hr).2).trans (by
      dsimp [w, chartBundleFieldWidth]; omega))
  refine table.trans ?_
  change (12 * w + 44) * H.wires.program.size + (2 * w + 6) * outputs + 8 ≤
    (12 * w + 44) * (outputs * gates) + (2 * w + 6) * outputs + 8
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _) _


end Sandwich
