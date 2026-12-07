import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.SquarefreeLayers
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity

/-! # Height and degree of an exact integer Cramer numerator -/

namespace RelativizedClasses

open Polynomial PolynomialSystems Matrix
open scoped Polynomial Matrix

private theorem integerCramerNumerator_fit {p r : ℤ[X]} {size bits : ℕ}
    (hsize : p.natDegree + 1 ≤ size)
    (hp : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (hr : ∀ i, |r.coeff i| ≤ (2 : ℤ) ^ bits)
    (i : ℕ) :
    |(symbolicSturmQuotient p r p.natDegree r.natDegree).coeff i| ≤
      (2 : ℤ) ^ remainderDeterminantBits size bits := by
  let d := p.natDegree - r.natDegree + 1
  by_cases hi : i < d
  · let k : Fin d := ⟨i, hi⟩
    let A := symbolicSturmQuotientMatrix r r.natDegree d
    let b := fun j : Fin d => p.coeff (r.natDegree + j.val)
    let M := A.updateCol k b
    rw [show i = k.val from rfl, symbolicSturmQuotient_coeff, Matrix.cramer_apply]
    change |M.det| ≤ _
    have hs : d ≤ size := by dsimp only [d]; omega
    have hd : (d : ℤ) ≤ 2 ^ size := by exact_mod_cast hs.trans Nat.lt_two_pow_self.le
    have he (j l : Fin d) : |M j l| ≤ (2 : ℤ) ^ bits := by
      simp only [M, Matrix.updateCol_apply, b, A, symbolicSturmQuotientMatrix, Matrix.of_apply]
      split_ifs
      · exact hp _
      · exact hr _
      · rw [abs_zero]; positivity
    calc
      |M.det| ≤ ((d : ℤ) * 2 ^ bits) ^ d :=
        LinearProgramming.abs_int_det_le_pow _ _ (by positivity) he
      _ ≤ ((2 : ℤ) ^ size * 2 ^ bits) ^ d :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hd (by positivity)) _
      _ = (2 : ℤ) ^ ((size + bits) * d) := by rw [← pow_add, ← pow_mul]
      _ ≤ (2 : ℤ) ^ remainderDeterminantBits size bits :=
        pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hs)
  · rw [symbolicSturmQuotient, finsetSum_coeff]
    have hz (j : Fin d) : i ≠ j.val := ne_of_gt (j.isLt.trans_le (Nat.le_of_not_gt hi))
    rw [Finset.sum_eq_zero (fun j _ => coeff_monomial_of_ne _ (hz j)), abs_zero]
    positivity

/-- No coefficient outside the active replacement columns contributes to the degree. -/
theorem integerCramerNumerator_degree (p r : ℤ[X]) :
    (symbolicSturmQuotient p r p.natDegree r.natDegree).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [symbolicSturmQuotient, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  apply coeff_monomial_of_ne
  have hj := j.isLt
  exact ne_of_gt (by omega)

/-- Determinant bounds apply directly to each coefficient word of the numerator. -/
theorem integerCramerNumerator_coeff_bound {p r : ℤ[X]} {size bits : ℕ}
    (hsize : p.natDegree + 1 ≤ size)
    (hp : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (hr : ∀ i, |r.coeff i| ≤ (2 : ℤ) ^ bits)
    (i : ℕ) :
    |(symbolicSturmQuotient p r p.natDegree r.natDegree).coeff i| ≤
      (2 : ℤ) ^ remainderDeterminantBits size bits :=
  integerCramerNumerator_fit hsize hp hr i

end RelativizedClasses
