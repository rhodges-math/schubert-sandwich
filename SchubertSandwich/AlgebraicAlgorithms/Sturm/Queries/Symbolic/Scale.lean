import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Frame
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Clearing Sylvester determinants by columns -/

namespace PolynomialSystems

open Matrix Polynomial
open scoped Polynomial Matrix BigOperators

variable {R : Type*} [CommRing R]

/-- First-block columns share the left scale, and second-block columns share the right scale. -/
def symbolicSturmColumnScale (m n j : ℕ) (a b : R) (k : Fin (symbolicSturmSize m n j)) : R :=
  if k.val < n - j then a else b

/-- Scaling the two input polynomials scales the matching Sturm matrix columns by a diagonal
factor. -/
theorem symbolicSturmMatrix_scaled (p q : R[X]) (m n j : ℕ) (a b : R) :
    symbolicSturmMatrix (C a * p) (C b * q) m n j =
      symbolicSturmMatrix p q m n j * Matrix.diagonal (symbolicSturmColumnScale m n j a b) := by
  ext i k
  rw [Matrix.mul_diagonal]
  simp only [symbolicSturmMatrix, symbolicSturmColumnScale, Matrix.of_apply]
  split <;> split
  · rw [coeff_C_mul, mul_comm]
  · rw [zero_mul]
  · rw [coeff_C_mul, mul_comm]
  · rw [zero_mul]

/-- Every replaced column omits its factor when the remaining columns are scaled. -/
private theorem cramer_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (d b : ι → R) (k : ι) :
    (M * Matrix.diagonal d).cramer b k = M.cramer b k * ∏ i, Function.update d k 1 i := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, ← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.updateCol_apply, Matrix.updateCol_apply]
  by_cases h : j = k
  · subst j
    simp only [ite_true, Function.update_self, mul_one]
  · simp only [ite_eq_right h, Function.update_of_ne h, Matrix.mul_diagonal]

private theorem columnScale_product {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → R) (k : ι) :
    (∏ i, Function.update d k 1 i) * d k = ∏ i, d i := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ k) d (1 : R), one_mul,
    Finset.sdiff_singleton_eq_erase, mul_comm]
  exact Finset.mul_prod_erase Finset.univ d (Finset.mem_univ k)

private theorem symbolicSturmShift_scaled (p q : R[X]) (m n j : ℕ) (a b : R)
    (k : Fin (symbolicSturmSize m n j)) :
    symbolicSturmShift (C a * p) (C b * q) n j k.val =
      C (symbolicSturmColumnScale m n j a b k) * symbolicSturmShift p q n j k.val := by
  simp only [symbolicSturmShift, symbolicSturmColumnScale]
  split <;> ring

/-- The determinant scales by the product of the column factors. -/
theorem symbolicSturmDet_scaled (p q : R[X]) (m n j : ℕ) (a b : R) :
    (symbolicSturmMatrix (C a * p) (C b * q) m n j).det =
      (symbolicSturmMatrix p q m n j).det * ∏ i, symbolicSturmColumnScale m n j a b i := by
  rw [symbolicSturmMatrix_scaled, Matrix.det_mul, Matrix.det_diagonal]

/-- The Cramer polynomial and its denominator scale by the same product. -/
theorem symbolicSturmNumerator_scaled (p q : R[X]) (m n j : ℕ) (a b : R) :
    symbolicSturmNumerator (C a * p) (C b * q) m n j =
      C (∏ i, symbolicSturmColumnScale m n j a b i) * symbolicSturmNumerator p q m n j := by
  let d := symbolicSturmColumnScale m n j a b
  let M := symbolicSturmMatrix p q m n j
  let e : Fin (symbolicSturmSize m n j) → R := symbolicSturmUnit _
  simp only [symbolicSturmNumerator, symbolicSturmMatrix_scaled, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change C ((M * Matrix.diagonal d).cramer e k) * _ =
    C (∏ i, d i) * (C (M.cramer e k) * _)
  rw [cramer_mul_diagonal, symbolicSturmShift_scaled]
  calc
    C (M.cramer e k * ∏ i, Function.update d k 1 i) *
        (C (d k) * symbolicSturmShift p q n j k.val) =
      C (M.cramer e k * ((∏ i, Function.update d k 1 i) * d k)) *
        symbolicSturmShift p q n j k.val := by rw [← mul_assoc, ← C_mul, mul_assoc]
    _ = _ := by
      rw [columnScale_product, C_mul]
      ac_rfl

/-- Clearing nonzero row denominators preserves all pivot flags. -/
theorem symbolicSturmDet_scaled_ne_zero_iff [IsDomain R] (p q : R[X]) (m n j : ℕ)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (symbolicSturmMatrix (C a * p) (C b * q) m n j).det ≠ 0 ↔
      (symbolicSturmMatrix p q m n j).det ≠ 0 := by
  rw [symbolicSturmDet_scaled, mul_ne_zero_iff]
  have h : (∏ i, symbolicSturmColumnScale m n j a b i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    unfold symbolicSturmColumnScale
    split <;> assumption
  exact and_iff_left h

end PolynomialSystems
