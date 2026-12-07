import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Division

/-! # The coefficient addresses of a tagged Sylvester or quotient matrix -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial Matrix

/-- The explicit degree tags determine the active square frame. -/
structure SturmMatrixTag where
  /-- Whether the matrix is the triangular quotient frame. -/
  quotient : Bool
  /-- The degree of the left input polynomial. -/
  leftDegree : ℕ
  /-- The degree of the right input polynomial. -/
  rightDegree : ℕ
  /-- The candidate remainder degree in the Sylvester frame. -/
  candidate : ℕ

namespace SturmMatrixTag

/-- A triangular frame uses one row for each possible quotient coefficient. -/
abbrev order (t : SturmMatrixTag) : ℕ :=
  if t.quotient then t.leftDegree - t.rightDegree + 1
  else symbolicSturmSize t.leftDegree t.rightDegree t.candidate

/-- A matrix entry is a constant or one coefficient of an input polynomial. -/
inductive CoefficientSource
  | zero
  | one
  | left (degree : ℕ)
  | right (degree : ℕ)

namespace CoefficientSource

variable {R : Type*} [CommRing R]

/-- Read the addressed coefficient without specialization. -/
def read (p q : R[X]) : CoefficientSource → R
  | .zero => 0
  | .one => 1
  | .left k => p.coeff k
  | .right k => q.coeff k

end CoefficientSource

/-- A shifted column below its coefficient address contributes zero. -/
def shifted (t : SturmMatrixTag) (row col : ℕ) : CoefficientSource :=
  if t.quotient then
    let degree := t.rightDegree + row
    if col ≤ degree then .right (degree - col) else .zero
  else
    let degree := t.candidate + row
    let block := t.rightDegree - t.candidate
    if col < block then
      if col ≤ degree then .left (degree - col) else .zero
    else
      let off := col - block
      if off ≤ degree then .right (degree - off) else .zero

/-- The replacement column is the unit vector or the top dividend coefficients. -/
def rhs (t : SturmMatrixTag) (row : ℕ) : CoefficientSource :=
  if t.quotient then .left (t.rightDegree + row)
  else if row = 0 then .one else .zero

/-- A tag inside the active order replaces one column. The order itself denotes
the unchanged determinant. -/
def entry (t : SturmMatrixTag) (slot row col : ℕ) : CoefficientSource :=
  if col = slot then t.rhs row else t.shifted row col

variable {R : Type*} [CommRing R]

/-- The common matrix form accepts the determinant tag and every Cramer tag. -/
noncomputable def matrix (t : SturmMatrixTag) (p q : R[X]) (slot : ℕ) :
    Matrix (Fin t.order) (Fin t.order) R := Matrix.of fun i j => (t.entry slot i.val j.val).read p q

/-- The last slot of a remainder tag uses the symbolic Sturm Sylvester matrix. -/
theorem matrix_sylvester (p q : R[X]) (m n j : ℕ) :
    (⟨false, m, n, j⟩ : SturmMatrixTag).matrix p q (symbolicSturmSize m n j) =
      symbolicSturmMatrix p q m n j := by
  ext i k
  have h : k.val ≠ symbolicSturmSize m n j := k.isLt.ne
  simp only [matrix, entry, h, ite_false, shifted, Bool.false_eq_true, Matrix.of_apply,
    symbolicSturmMatrix]
  split_ifs <;> rfl

/-- A remainder numerator slot replaces its Sylvester column by the Cramer unit vector. -/
theorem matrix_sylvester_cramer (p q : R[X]) (m n j : ℕ)
    (k : Fin (symbolicSturmSize m n j)) :
    (⟨false, m, n, j⟩ : SturmMatrixTag).matrix p q k.val =
      (symbolicSturmMatrix p q m n j).updateCol k (symbolicSturmUnit _) := by
  ext i c
  rw [Matrix.updateCol_apply]
  by_cases h : c = k
  · subst c
    simp only [matrix, Matrix.of_apply, entry, ite_true, rhs, Bool.false_eq_true, ite_false,
      symbolicSturmUnit]
    split_ifs <;> rfl
  · have hv : c.val ≠ k.val := fun he => h (Fin.ext he)
    simp only [matrix, Matrix.of_apply, entry, ite_eq_right hv, ite_eq_right h, shifted,
      Bool.false_eq_true, ite_false, symbolicSturmMatrix]
    split_ifs <;> rfl

/-- A quotient numerator slot replaces its matrix column by the corresponding shifted dividend
coefficients. -/
theorem matrix_quotient_cramer (p q : R[X]) (m n j : ℕ) (k : Fin (m - n + 1)) :
    (⟨true, m, n, j⟩ : SturmMatrixTag).matrix p q k.val =
      (symbolicSturmQuotientMatrix q n (m - n + 1)).updateCol k (fun i => p.coeff (n + i.val)) := by
  ext i c
  rw [Matrix.updateCol_apply]
  by_cases h : c = k
  · subst c
    simp only [matrix, Matrix.of_apply, entry, ite_true, rhs, CoefficientSource.read]
  · have hv : c.val ≠ k.val := fun he => h (Fin.ext he)
    simp only [matrix, Matrix.of_apply, entry, ite_eq_right hv, ite_eq_right h, shifted,
      ite_true, symbolicSturmQuotientMatrix]
    split_ifs <;> rfl

end SturmMatrixTag

end PolynomialSystems
