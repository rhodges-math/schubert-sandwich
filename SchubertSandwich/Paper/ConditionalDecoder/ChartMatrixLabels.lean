import SchubertSandwich.Paper.ConditionalMatrixWires
import Mathlib.Logic.Equiv.Fin.Basic
import Complexitylib.Classes.P.Unary

/-! # Row-major positions of the real and imaginary entries of a saved matrix -/

namespace Sandwich

open Complexity

private def realImaginaryOrder : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by
    apply Fin.ext
    have h := i.isLt
    by_cases h₁ : i.val = 1
    · simp only [h₁, decide_true, ite_true]
      rfl
    · have h₀ : i.val = 0 := by omega
      simp [h₀]

/-- A matrix word has two consecutive scalar entries at each row and column. -/
def chartMatrixOrder (n : ℕ) : MatrixWireLabel n ≃ Fin ((n * n) * 2) :=
  (finProdFinEquiv.prodCongr realImaginaryOrder).trans finProdFinEquiv

/-- The scalar label is the parity, column, and row of its linear address. -/
theorem chartMatrixOrder_apply (n : ℕ) (i j : Fin n) (imaginary : Bool) :
    (chartMatrixOrder n ((i, j), imaginary)).val =
      (if imaginary then 1 else 0) + 2 * (j.val + n * i.val) := by
  cases imaginary <;> rfl

/-- The chart word writer reads the real-imaginary flag, column, and row by division and
remainder. -/
def chartMatrixAddress (n index : ℕ) : (ℕ × ℕ) × Bool :=
  ((index / 2 / n, index / 2 % n), index % 2 = 1)

/-- These arithmetic fields invert the chart's published scalar numbering. -/
theorem chartMatrixAddress_spec (n : ℕ) (i j : Fin n) (imaginary : Bool) :
    chartMatrixAddress n (chartMatrixOrder n ((i, j), imaginary)).val =
      ((i.val, j.val), imaginary) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [chartMatrixOrder_apply]
  unfold chartMatrixAddress
  cases imaginary
  · simp [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
  · simp [Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

/-- The row is an FP unary function of the unary rank and entry index. -/
theorem chartMatrixRow_unary {N I : List Bool → ℕ} (hn : UnaryFn N) (hi : UnaryFn I) :
    UnaryFn (fun x => (chartMatrixAddress (N x) (I x)).1.1) :=
  (hi.div (UnaryFn.const 2)).div hn

/-- The column can be computed with the same short unary fields. -/
theorem chartMatrixColumn_unary {N I : List Bool → ℕ} (hn : UnaryFn N) (hi : UnaryFn I) :
    UnaryFn (fun x => (chartMatrixAddress (N x) (I x)).1.2) :=
  (hi.div (UnaryFn.const 2)).mod hn

/-- The odd output position selects the imaginary component. -/
theorem chartMatrixImaginary_fpPred {N I : List Bool → ℕ} (hi : UnaryFn I) :
    FPPred (fun x => (chartMatrixAddress (N x) (I x)).2) :=
  (FPPred.eq (hi.mod (UnaryFn.const 2)) (UnaryFn.const 1)).of_iff (fun _ => by simp
    [chartMatrixAddress])

end Sandwich
