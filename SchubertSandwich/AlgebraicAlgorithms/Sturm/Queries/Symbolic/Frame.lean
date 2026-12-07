import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerEvaluation

/-! # Explicit-degree Sylvester frames over a coefficient ring -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial Matrix BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The two blocks of multiplier coefficients at a candidate degree. -/
abbrev symbolicSturmSize (m n j : ℕ) : ℕ := (n - j) + (m - j)

/-- One column is a shifted coefficient of either input, at the specified degrees. -/
noncomputable def symbolicSturmMatrix (p q : R[X]) (m n j : ℕ) :
    Matrix (Fin (symbolicSturmSize m n j)) (Fin (symbolicSturmSize m n j)) R :=
  Matrix.of fun i k =>
    if k.val < n - j then
      if k.val ≤ j + i.val then p.coeff (j + i.val - k.val) else 0
    else
      if k.val - (n - j) ≤ j + i.val then
        q.coeff (j + i.val - (k.val - (n - j)))
      else 0

/-- A ring homomorphism commutes with forming the symbolic Sturm matrix. -/
theorem map_symbolicSturmMatrix (f : R →+* S) (p q : R[X]) (m n j : ℕ) :
    (symbolicSturmMatrix p q m n j).map f = symbolicSturmMatrix (p.map f) (q.map f) m n j := by
  ext i k
  simp only [symbolicSturmMatrix, Matrix.of_apply, Matrix.map_apply, Polynomial.coeff_map]
  split <;> split <;> simp only [map_zero]

variable {K : Type*} [Field K]

/-- When the tags are the degrees, the frame is the monic remainder frame. -/
theorem symbolicSturmMatrix_eq (p q : K[X]) (j : ℕ) :
    symbolicSturmMatrix p q p.natDegree q.natDegree j = remainderSylvesterMatrix p q j := by
  ext i k
  induction k using Fin.addCases with
  | left k =>
    simp only [symbolicSturmMatrix, Matrix.of_apply, Fin.val_castAdd,
      ite_eq_left k.isLt, remainderSylvesterMatrix_left]
  | right k =>
    have h : ¬ q.natDegree - j + k.val < q.natDegree - j := by omega
    simp only [symbolicSturmMatrix, Matrix.of_apply, Fin.val_natAdd,
      ite_eq_right h, Nat.add_sub_cancel_left, remainderSylvesterMatrix_right]

/-- A column replacement commutes with coefficient specialization. -/
theorem map_symbolicCramer {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S)
    (M : Matrix ι ι R) (b : ι → R) (k : ι) :
    f (M.cramer b k) = (M.map f).cramer (f ∘ b) k := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det]
  change ((M.updateCol k b).map f).det = _
  congr 1
  ext i j
  simp only [Matrix.updateCol_apply, Matrix.map_apply, Function.comp_apply]
  split <;> rfl

/-- The right hand side for a monic remainder has its one in the initial row. -/
def symbolicSturmUnit (s : ℕ) (i : Fin s) : R := if i.val = 0 then 1 else 0

/-- A ring homomorphism preserves the symbolic Sturm unit vector. -/
theorem map_symbolicSturmUnit (f : R →+* S) (s : ℕ) :
    f ∘ (symbolicSturmUnit s : Fin s → R) = symbolicSturmUnit s := by
  funext i
  simp only [symbolicSturmUnit, Function.comp_apply]
  split <;> simp

/-- The shift multiplying one Cramer numerator. -/
noncomputable def symbolicSturmShift (p q : R[X]) (n j k : ℕ) : R[X] :=
  if k < n - j then X ^ k * p else X ^ (k - (n - j)) * q

/-- Mapping coefficients by a ring homomorphism commutes with forming the shifted Sturm
polynomial. -/
theorem map_symbolicSturmShift (f : R →+* S) (p q : R[X]) (n j k : ℕ) :
    (symbolicSturmShift p q n j k).map f = symbolicSturmShift (p.map f) (q.map f) n j k := by
  simp only [symbolicSturmShift]
  split <;> simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- Unscaled Cramer combination. Its shared denominator is the frame determinant. -/
noncomputable def symbolicSturmNumerator (p q : R[X]) (m n j : ℕ) : R[X] :=
  let M := symbolicSturmMatrix p q m n j
  ∑ k : Fin (symbolicSturmSize m n j),
    C (M.cramer (symbolicSturmUnit _) k) * symbolicSturmShift p q n j k

/-- Mapping coefficients by a ring homomorphism commutes with the Cramer numerator construction. -/
theorem map_symbolicSturmNumerator (f : R →+* S) (p q : R[X]) (m n j : ℕ) :
    (symbolicSturmNumerator p q m n j).map f = symbolicSturmNumerator (p.map f) (q.map f) m
      n j := by
  simp only [symbolicSturmNumerator, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul, map_C, map_symbolicCramer, map_symbolicSturmMatrix,
    map_symbolicSturmUnit, map_symbolicSturmShift]

/-- With degree tags accurate, one Cramer numerator stores the whole monic row
after multiplication by the common nonzero denominator. -/
theorem symbolicSturmNumerator_eq [Infinite K] (p q : K[X]) (j : ℕ)
    (hdet : (remainderSylvesterMatrix p q j).det ≠ 0) :
    symbolicSturmNumerator p q p.natDegree q.natDegree j =
      C (remainderSylvesterMatrix p q j).det * remainderMonicPolynomial p q j := by
  apply Polynomial.funext
  intro x
  rw [eval_mul, eval_C, remainderMonicPolynomial_eval_eq_cramer]
  rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  simp only [symbolicSturmNumerator, symbolicSturmMatrix_eq, eval_finsetSum,
    eval_mul, eval_C, symbolicSturmShift, apply_ite (eval x), eval_pow, eval_X]
  rfl

end PolynomialSystems
