import SchubertSandwich.Paper.ConditionalDecoder.OrderedBundleWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartMatrixLabels
import SchubertSandwich.Paper.ConditionalDecoder.ChartPrimitiveWords

/-! # The ordered matrix compiler for elementary factors and other local entry writers -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- The ordered matrix folder reads rows, columns and real-imaginary flags by compact address. -/
def orderedMatrixWord (n coordinates gates : ℕ) (entry : ℕ → ℕ → Bool → List Bool) : List Bool :=
  orderedBundleWord coordinates (n * n * 2) gates 4 fun k =>
    let a := chartMatrixAddress n k
    entry a.1.1 a.1.2 a.2

/-- Compiling the entry family preserves polynomial time with its explicit unary shape. -/
theorem orderedMatrixWord_mem_FP {N C G : List Bool → ℕ}
    {entry : List Bool → ℕ → ℕ → Bool → List Bool}
    (hn : UnaryFn N) (hc : UnaryFn C) (hg : UnaryFn G)
    (h : ∀ {R S : List Bool → ℕ} (b : Bool), UnaryFn R → UnaryFn S →
      (fun x => entry (pairFst x) (R x) (S x) b) ∈ FP) :
    (fun x => orderedMatrixWord (N x) (C x) (G x) (entry x)) ∈ FP := by
  let idx : List Bool → ℕ := fun x => (pairSnd x).length
  have hn' := hn.comp pairFst_mem_FP
  have hi : UnaryFn idx := UnaryFn.length pairSnd_mem_FP
  have hrow := chartMatrixRow_unary hn' hi
  have hcol := chartMatrixColumn_unary hn' hi
  have hflag := chartMatrixImaginary_fpPred (N := fun x => N (pairFst x)) hi
  apply orderedBundleWord_mem_FP hc ((hn.mul hn).mul (UnaryFn.const 2)) hg (UnaryFn.const 4)
  refine mem_FP_of_eq (FPPred.ite_mem_FP hflag (h true hrow hcol) (h false hrow hcol)) fun x => ?_
  dsimp only [idx]
  cases (chartMatrixAddress (N (pairFst x)) (pairSnd x).length).2 <;> simp

/-- The typed labels on the ordered compilation match the real and imaginary outputs. -/
def matrixFromExpressions {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) : MatrixWires ι n :=
  LabelledWires.ofOrderedExpr (chartMatrixOrder n)
    (fun l => if l.2 then (A l.1.1 l.1.2).2 else (A l.1.1 l.1.2).1)

/-- The packed ordered matrix stores the rational constants of the selected scalar expressions. -/
def matrixFromExpressionsLiterals {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) :
    RationalProgramLiterals (matrixFromExpressions A).program :=
  LabelledWires.ofOrderedExprLiterals (chartMatrixOrder n)
    (fun l => if l.2 then (A l.1.1 l.1.2).2 else (A l.1.1 l.1.2).1)

/-- A raw matrix writer agrees with the typed compilation when its entries agree at each address. -/
theorem orderedMatrixWord_spec {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (D : Set (ι → ℝ))
    (index : ι → ℕ) (coordinates gates : ℕ) (hindex : ∀ i, index i < coordinates)
    (hf : ∀ i j, (A i j).Valid D 4) (hg : ∀ i j, (A i j).gates ≤ gates)
    (entry : ℕ → ℕ → Bool → List Bool)
    (hs : ∀ (i j : Fin n) (b : Bool),
      entry i.val j.val b = (if b then (A i j).2 else (A i j).1).chartWord index) :
    orderedMatrixWord n coordinates gates entry =
      chartWireTable (matrixFromExpressions A) (chartMatrixOrder n) index
        (matrixFromExpressionsLiterals A) := by
  unfold orderedMatrixWord matrixFromExpressions matrixFromExpressionsLiterals
  refine orderedBundleWord_spec (chartMatrixOrder n)
    (fun l => if l.2 then (A l.1.1 l.1.2).2 else (A l.1.1 l.1.2).1)
    index coordinates gates 4 hindex D ?_ ?_ _ ?_
  · rintro ⟨⟨i, j⟩, b⟩
    cases b
    · exact (hf i j).1
    · exact (hf i j).2
  · rintro ⟨⟨i, j⟩, b⟩
    have h := hg i j
    unfold ComplexWireExpr.gates at h
    cases b <;> simp <;> omega
  · intro k
    obtain ⟨⟨⟨i, j⟩, b⟩, rfl⟩ := (chartMatrixOrder n).surjective k
    rw [chartMatrixAddress_spec, Equiv.symm_apply_apply]
    exact hs i j b

/-- Matrix values are independent of the order used to assign output labels. -/
theorem matrixFromExpressions_eval {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (x : ι → ℝ) :
    (matrixFromExpressions A).matrix x = A.eval x := by
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · simpa only [MatrixWires.matrix, MatrixWireExpr.eval, ComplexWireExpr.eval,
      matrixFromExpressions, Bool.false_eq_true, ite_false] using
      LabelledWires.ofOrderedExpr_value (chartMatrixOrder n)
        (fun l => if l.2 then (A l.1.1 l.1.2).2 else (A l.1.1 l.1.2).1) x ((i, j), false)
  · simpa only [MatrixWires.matrix, MatrixWireExpr.eval, ComplexWireExpr.eval,
      matrixFromExpressions, ite_true] using
      LabelledWires.ofOrderedExpr_value (chartMatrixOrder n)
        (fun l => if l.2 then (A l.1.1 l.1.2).2 else (A l.1.1 l.1.2).1) x ((i, j), true)

end Sandwich
