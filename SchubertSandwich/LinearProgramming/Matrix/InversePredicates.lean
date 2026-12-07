import SchubertSandwich.LinearProgramming.Matrix.InverseTestBounds

/-!
# Polynomial-time cleared inverse tests

All tests use the safe total inverse outputs and bounded integer comparisons. The explicit
nonsingularity conjunct preserves the conditioning test on rejected matrices.
-/

namespace LinearProgramming

open Complexity

/-- The cleared conditioning test, evaluated through the total inverse outputs. -/
def inverseGoodTest (B : ℕ → ℕ → ℤ) (d : ℕ) (D b Q : ℤ) : Prop :=
  (Matrix.of fun a b : Fin d => B a b).det ≠ 0 ∧
    ∀ i < d, 4 * safeInverseRowSum B d D i * b ≤ safeInverseDen B d * Q

/-- The common comparison width is polynomial-time from its unary budgets. -/
theorem inverseTestWidth_unary {D U V T Q R E X : List Bool → ℕ}
    (hD : UnaryFn D) (hU : UnaryFn U) (hV : UnaryFn V) (hT : UnaryFn T)
    (hQ : UnaryFn Q) (hR : UnaryFn R) (hE : UnaryFn E) (hX : UnaryFn X) :
    UnaryFn fun z => inverseTestWidth (D z) (U z) (V z) (T z) (Q z) (R z) (E z) (X z) :=
  (((((((UnaryFn.const 2).mul (inverseWordWidth_unary hD hU hV)).add hT).add hQ).add hR).add
    hE).add hX).add (UnaryFn.const 16)

/-- The exact cleared conditioning test is a polynomial-time predicate on every input. -/
theorem inverseGoodTest_fpPred {W D U V T Q R E Z : List Bool → ℕ}
    {Scale Budget Denom : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ}
    {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hScale : WordFn W Scale)
    (hBudget : WordFn W Budget) (hDenom : WordFn W Denom)
    (hScaleBound : ∀ z, |Scale z| ≤ (2 : ℤ) ^ V z)
    (hBudgetBound : ∀ z, |Budget z| ≤ (2 : ℤ) ^ T z)
    (hDenomBound : ∀ z, |Denom z| ≤ (2 : ℤ) ^ Q z)
    (hX : X ∈ FP) (hrep : ∀ z, X z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseTestWidth (D z) (U z) (V z) (T z) (Q z) (R z) (E z) (Z z) ≤ W z) :
    FPPred fun z => inverseGoodTest (B z) (D z) (Scale z) (Budget z) (Denom z) := by
  have hbase : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z := fun z => by
    have h := inverseTestWidth_action (hwidth z)
    omega
  have hnonsingular := inverseNonsingular_fpPred hW hD hX hrep hB hbase
  have hden := safeInverseDen_wordFn hW hD hX hrep hB hbase
  have hrows := safeInverseRowSum_wordFn (hW.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
    UnaryFn.idx (hScale.comp pairFst_mem_FP) (fun y => hScaleBound (pairFst y))
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hbase (pairFst y))
  have hleft := ((WordFn.const (hW.comp pairFst_mem_FP) 4).mul hrows).mul
    (hBudget.comp pairFst_mem_FP)
  have hright := (hden.comp pairFst_mem_FP).mul (hDenom.comp pairFst_mem_FP)
  have hcmp := FPPred.le_of_wordFn hleft hright (fun y =>
    inverseTest_good_fits (hB (pairFst y)) (Scale (pairFst y)) (hScaleBound (pairFst y))
      (Budget (pairFst y)) (Denom (pairFst y)) (hBudgetBound (pairFst y))
      (hDenomBound (pairFst y)) (hwidth (pairFst y)) (pairSnd y).length)
  have hall := FPPred.forall_lt hD hcmp
  simpa only [inverseGoodTest, pairFst_pair, pairSnd_pair, List.length_replicate] using
    hnonsingular.and hall

end LinearProgramming
