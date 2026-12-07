import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Matrix

/-! # The shifted coefficient sums of the two tagged Cramer numerators -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial BigOperators

/-- Coefficient reads for the Sylvester combination use the same shifted
entry rule, starting at power zero. -/
def SturmMatrixTag.shiftTag (t : SturmMatrixTag) : SturmMatrixTag :=
  ⟨false, 0, t.rightDegree - t.candidate, 0⟩

variable {R : Type*} [CommRing R]

/-- The shifted numerator read returns the requested coefficient of the symbolic Sturm shift. -/
theorem shifted_read_eq (p q : R[X]) (m n j slot power : ℕ) :
    ((⟨false, m, n, j⟩ : SturmMatrixTag).shiftTag.shifted power slot).read p q =
      (symbolicSturmShift p q n j slot).coeff power := by
  by_cases h : slot < n - j
  · rw [symbolicSturmShift, ite_eq_left h, coeff_X_pow_mul']
    simp only [SturmMatrixTag.shiftTag, SturmMatrixTag.shifted, Bool.false_eq_true,
      ite_false, Nat.zero_add, Nat.sub_zero, ite_eq_left h]
    split_ifs <;> rfl
  · rw [symbolicSturmShift, ite_eq_right h, coeff_X_pow_mul']
    simp only [SturmMatrixTag.shiftTag, SturmMatrixTag.shifted, Bool.false_eq_true,
      ite_false, Nat.zero_add, Nat.sub_zero, ite_eq_right h]
    split_ifs <;> rfl

/-- Each raw numerator coefficient is a dot product of tagged determinants
with shifted input coefficients. -/
theorem coeff_symbolicSturmNumerator_tagged (p q : R[X]) (m n j power : ℕ) :
    let t : SturmMatrixTag := ⟨false, m, n, j⟩
    (symbolicSturmNumerator p q m n j).coeff power =
      ∑ slot : Fin t.order, (t.matrix p q slot.val).det *
        (t.shiftTag.shifted power slot.val).read p q := by
  intro t
  rw [symbolicSturmNumerator, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_C_mul, shifted_read_eq, SturmMatrixTag.matrix_sylvester_cramer, Matrix.cramer_apply]

/-- A quotient numerator stores the replaced-column determinants in
ascending coefficient order. Padding beyond the quotient frame is zero. -/
theorem coeff_symbolicSturmQuotient_tagged (p q : R[X]) (m n j power : ℕ) :
    let t : SturmMatrixTag := ⟨true, m, n, j⟩
    (symbolicSturmQuotient p q m n).coeff power =
      if power < t.order then (t.matrix p q power).det else 0 := by
  intro t
  rw [symbolicSturmQuotient, Polynomial.finsetSum_coeff]
  by_cases h : power < t.order
  · let k : Fin (m - n + 1) := ⟨power, h⟩
    rw [ite_eq_left h, Finset.sum_eq_single k]
    · have hk : k.val = power := rfl
      rw [coeff_monomial, ite_eq_left hk, ← hk, SturmMatrixTag.matrix_quotient_cramer,
        Matrix.cramer_apply]
    · intro i _ hi
      have hn : i.val ≠ power := fun he => hi (Fin.ext he)
      rw [coeff_monomial, ite_eq_right hn]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k _
    have hk : k.val ≠ power := fun he => h (he ▸ k.isLt)
    rw [coeff_monomial, ite_eq_right hk]

end PolynomialSystems
