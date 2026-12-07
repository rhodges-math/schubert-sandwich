import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Truncated polynomial convolution as a matrix product -/

namespace RelativizedClasses

open Polynomial Finset
open scoped Polynomial BigOperators

/-- Put coefficients of the first operand on the lower diagonals. -/
def convolutionToeplitz {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if j.val ≤ i.val then p.coeff (i.val - j.val) else 0

/-- Put coefficients of the second operand in the first column. -/
def convolutionColumn {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if j.val = 0 then p.coeff i.val else 0

/-- The product's first column gives exactly the retained coefficients. -/
theorem convolutionMatrix_coeff {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    (p q : R[X]) (i : Fin n) :
    (convolutionToeplitz p n * convolutionColumn q n) i 0 = (p * q).coeff i.val := by
  let f := fun k : ℕ => p.coeff (i.val - k) * q.coeff k
  have hsub : range (i.val + 1) ⊆ range n := range_subset_range.mpr i.isLt
  calc
    _ = ∑ k : Fin n, if k.val ≤ i.val then f k.val else 0 := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro j _
      simp only [convolutionToeplitz, convolutionColumn, Fin.val_zero, ite_true, f]
      by_cases h : j.val ≤ i.val <;> simp [h]
    _ = ∑ k ∈ range n, if k ≤ i.val then f k else 0 :=
      Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then f k else 0) n
    _ = ∑ k ∈ range (i.val + 1), if k ≤ i.val then f k else 0 := by
      symm
      apply sum_subset hsub
      intro k _ hk
      exact ite_eq_right (by simpa only [mem_range, Nat.lt_succ_iff] using hk)
    _ = ∑ k ∈ range (i.val + 1), f k := by
      apply sum_congr rfl
      intro k hk
      exact ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by
      rw [mul_comm p q, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro k _
      exact mul_comm _ _

end RelativizedClasses
