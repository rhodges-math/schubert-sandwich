import SchubertSandwich.Paper.ConditionalDecoder.MatrixCompileLeaves

/-! # Identity matrix for the empty chart word -/

noncomputable section

namespace Sandwich

open Complexity

private def chartIdentityScalar (i j : ℕ) (b : Bool) : List Bool :=
  if b then chartLiteralWord (chartRationalWord 0)
  else if i = j then chartLiteralWord (chartRationalWord 1) else chartLiteralWord
    (chartRationalWord 0)

/-- Compile the original identity matrix at the base of the right-to-left chart product. -/
def chartIdentityWord (n coordinates : ℕ) : List Bool :=
  orderedMatrixWord n coordinates 2 chartIdentityScalar

/-- The identity has only two possible emitted scalar codes. -/
theorem chartIdentityWord_mem_FP {N C : List Bool → ℕ} (hn : UnaryFn N) (hc : UnaryFn C) :
    (fun x => chartIdentityWord (N x) (C x)) ∈ FP := by
  apply orderedMatrixWord_mem_FP (entry := fun _ => chartIdentityScalar) hn hc (UnaryFn.const 2)
  intro I J b hi hj
  cases b with
  | false =>
    have base := FPPred.ite_mem_FP (FPPred.eq hi hj)
      (constFn_mem_FP (chartLiteralWord (chartRationalWord 1)))
      (constFn_mem_FP (chartLiteralWord (chartRationalWord 0)))
    exact mem_FP_of_eq base (fun _ => rfl)
  | true => exact constFn_mem_FP (chartLiteralWord (chartRationalWord 0))

/-- The typed empty product is the real identity. -/
def chartIdentityExpr (ι : Type*) (n : ℕ) : MatrixWireExpr ι n :=
  fun i j => ComplexWireExpr.real (if i = j then 1 else 0)

/-- The identity words give the same symbolic diagonal and zero off the diagonal. -/
theorem chartIdentityWord_spec {ι : Type*} (n coordinates : ℕ) (index : ι → ℕ)
    (hindex : ∀ i, index i < coordinates) :
    let A := chartIdentityExpr ι n
    chartIdentityWord n coordinates =
      chartWireTable (matrixFromExpressions A) (chartMatrixOrder n) index
        (matrixFromExpressionsLiterals A) := by
  dsimp only
  unfold chartIdentityWord
  apply orderedMatrixWord_spec (chartIdentityExpr ι n) Set.univ _ _ _ hindex
  · intro i j
    have hzero : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4 := by decide
    have hone : (1 : ℚ).num.natAbs.size + (1 : ℚ).den.size ≤ 4 := by decide
    by_cases he : i = j
    · rw [chartIdentityExpr, ite_eq_left he]
      exact ⟨hone, hzero⟩
    · rw [chartIdentityExpr, ite_eq_right he]
      exact ⟨hzero, hzero⟩
  · intro i j
    by_cases he : i = j
    · rw [chartIdentityExpr, ite_eq_left he]
      exact (by decide : 2 ≤ 2)
    · rw [chartIdentityExpr, ite_eq_right he]
      exact (by decide : 2 ≤ 2)
  · intro i j b
    have h : i.val = j.val ↔ i = j := Fin.ext_iff.symm
    cases b <;> by_cases he : i = j <;>
      simp [h, he, chartIdentityScalar, chartIdentityExpr, ComplexWireExpr.real] <;> exact
        chartLiteralWord_eq_expr _ _

end Sandwich
