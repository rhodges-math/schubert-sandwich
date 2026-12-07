import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Int.DivMod

/-! # Coefficients of an integer polynomial from parallel determinant samples -/

namespace PolynomialSystems

open Polynomial Matrix Finset
open scoped Polynomial BigOperators

/-- The integer sample points are increasing and independent of the polynomial. -/
abbrev integerGridVandermonde (count : ℕ) : Matrix (Fin count) (Fin count) ℤ :=
  Matrix.vandermonde (fun i => (i.val : ℤ))

/-- The denominator in Cramer's rule is positive for the usual sample order. -/
theorem integerGridVandermonde_det_pos (count : ℕ) :
    0 < (integerGridVandermonde count).det := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  have hf : i < j := Finset.mem_Ioi.mp hj
  have h : i.val < j.val := hf
  exact sub_pos.mpr (by exact_mod_cast h)

/-- Multiplying the dense coefficient vector gives the evaluations on the integer grid. -/
theorem integerGridVandermonde_mulVec (p : ℤ[X]) {count : ℕ} (h : p.natDegree < count) :
    (integerGridVandermonde count) *ᵥ (fun j => p.coeff j.val) = fun i => p.eval (i.val : ℤ) := by
  funext i
  rw [Polynomial.eval_eq_sum_range' h, ← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mulVec, dotProduct, integerGridVandermonde, Matrix.vandermonde_apply, mul_comm]

/-- The Cramer numerator is an exact integer multiple of the coefficient. -/
theorem integerGridVandermonde_cramer (p : ℤ[X]) {count : ℕ} (h : p.natDegree < count)
    (j : Fin count) :
    (integerGridVandermonde count).cramer (fun i => p.eval (i.val : ℤ)) j =
      (integerGridVandermonde count).det * p.coeff j.val := by
  let V := integerGridVandermonde count
  let x := fun i : Fin count => p.coeff i.val
  let y := fun i : Fin count => p.eval (i.val : ℤ)
  have hEval : V *ᵥ x = y := integerGridVandermonde_mulVec p h
  have hn := (integerGridVandermonde_det_pos count).ne'
  have he := V.mulVec_cramer y
  rw [← hEval, ← Matrix.mulVec_smul] at he
  have hvec := Matrix.mulVec_injective_of_det_ne_zero hn he
  have hj := congrFun hvec j
  rw [hEval] at hj
  exact hj

/-- The positive-denominator integer division recovers every coefficient exactly. -/
theorem integerGridVandermonde_coeff (p : ℤ[X]) {count : ℕ} (h : p.natDegree < count)
    (j : Fin count) :
    (integerGridVandermonde count).cramer (fun i => p.eval (i.val : ℤ)) j /
      (integerGridVandermonde count).det = p.coeff j.val := by
  rw [integerGridVandermonde_cramer p h]
  exact Int.mul_ediv_cancel_left _ (integerGridVandermonde_det_pos count).ne'

end PolynomialSystems
