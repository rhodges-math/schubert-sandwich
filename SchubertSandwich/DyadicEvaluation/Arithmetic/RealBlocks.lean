import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Exact real block matrices for complex products

The real block matrix `[[Re,-Im],[Im,Re]]` is multiplicative. It therefore represents complex
matrix products by real matrix products with twice the matrix dimension.
-/

namespace DyadicEvaluation

/-- A scalar real or imaginary entry placed in the standard real two-by-two block. -/
def realBlockEntry {R : Type*} [Neg R] (re im : R) (p q : Fin 2) : R :=
  if p = q then re else if p = 0 then -im else im

/-- The real block matrix built from two matrices of real and imaginary coefficients. -/
def realBlockMatrix {m n R : Type*} [Neg R] (re im : Matrix m n R) :
    Matrix (Fin 2 × m) (Fin 2 × n) R :=
  fun p q => realBlockEntry (re p.2 q.2) (im p.2 q.2) p.1 q.1

/-- Multiplication of real block matrices is the usual real-imaginary coefficient product rule. -/
theorem realBlockMatrix_mul {m n k R : Type*} [Fintype n] [Ring R]
    (A C : Matrix m n R) (B D : Matrix n k R) :
    realBlockMatrix A C * realBlockMatrix B D =
      realBlockMatrix (A * B - C * D) (A * D + C * B) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;>
    simp [realBlockMatrix, realBlockEntry, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_neg_distrib,
      sub_eq_add_neg, neg_mul, mul_neg] <;> abel

/-- The real block matrix of the identity and zero imaginary matrix is the larger identity. -/
theorem realBlockMatrix_one {n R : Type*} [DecidableEq n] [Ring R] :
    realBlockMatrix (1 : Matrix n n R) 0 = 1 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;> by_cases hij : i = j <;>
    simp [realBlockMatrix, realBlockEntry, Matrix.one_apply, hij, Prod.mk.injEq]

/-- The exact real matrix representing a complex matrix on real and imaginary coordinates. -/
def complexRealMatrix {m n : Type*} (A : Matrix m n ℂ) :
    Matrix (Fin 2 × m) (Fin 2 × n) ℝ :=
  realBlockMatrix (fun i j => (A i j).re) (fun i j => (A i j).im)

/-- Real block representation preserves complex matrix multiplication exactly. -/
theorem complexRealMatrix_mul {m n k : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    complexRealMatrix (A * B) = complexRealMatrix A * complexRealMatrix B := by
  let Ar : Matrix m n ℝ := fun i j => (A i j).re
  let Ai : Matrix m n ℝ := fun i j => (A i j).im
  let Br : Matrix n k ℝ := fun i j => (B i j).re
  let Bi : Matrix n k ℝ := fun i j => (B i j).im
  have hre : ((fun i j => ((A * B) i j).re) : Matrix m k ℝ) = Ar * Br - Ai * Bi := by
    ext i j
    change (∑ a : n, A i a * B a j).re =
      (∑ a : n, (A i a).re * (B a j).re) - ∑ a : n, (A i a).im * (B a j).im
    simp only [Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  have him : ((fun i j => ((A * B) i j).im) : Matrix m k ℝ) = Ar * Bi + Ai * Br := by
    ext i j
    change (∑ a : n, A i a * B a j).im =
      (∑ a : n, (A i a).re * (B a j).im) + ∑ a : n, (A i a).im * (B a j).re
    simp only [Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
  change realBlockMatrix ((fun i j => ((A * B) i j).re) : Matrix m k ℝ)
    ((fun i j => ((A * B) i j).im) : Matrix m k ℝ) =
      realBlockMatrix Ar Ai * realBlockMatrix Br Bi
  rw [hre, him]
  exact (realBlockMatrix_mul Ar Ai Br Bi).symm

/-- The real block representation preserves the complex identity matrix. -/
theorem complexRealMatrix_one {n : Type*} [DecidableEq n] :
    complexRealMatrix (1 : Matrix n n ℂ) = 1 := by
  have hre : (fun i j => ((1 : Matrix n n ℂ) i j).re) = (1 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have him : (fun i j => ((1 : Matrix n n ℂ) i j).im) = (0 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [complexRealMatrix, hre, him, realBlockMatrix_one]

/-- Real block representation preserves zero complex matrices. -/
theorem complexRealMatrix_zero {m n : Type*} :
    complexRealMatrix (0 : Matrix m n ℂ) = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;> simp [complexRealMatrix, realBlockMatrix, realBlockEntry]

/-- Real block representation preserves addition of complex matrices. -/
theorem complexRealMatrix_add {m n : Type*} (A B : Matrix m n ℂ) :
    complexRealMatrix (A + B) = complexRealMatrix A + complexRealMatrix B := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;>
    simp [complexRealMatrix, realBlockMatrix, realBlockEntry, Matrix.add_apply]
  abel

/-- Complex adjoint becomes ordinary transpose under the real block representation. -/
theorem complexRealMatrix_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    complexRealMatrix A.conjTranspose = (complexRealMatrix A).transpose := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p <;> fin_cases q <;>
    simp [complexRealMatrix, realBlockMatrix, realBlockEntry, Matrix.conjTranspose_apply,
      Matrix.transpose_apply]

/-- Exact realification as a ring homomorphism on square complex matrices. -/
def complexRealMatrixHom (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →+* Matrix (Fin 2 × n) (Fin 2 × n) ℝ where
  toFun := complexRealMatrix
  map_zero' := complexRealMatrix_zero
  map_one' := complexRealMatrix_one
  map_add' := complexRealMatrix_add
  map_mul' := complexRealMatrix_mul

end DyadicEvaluation
