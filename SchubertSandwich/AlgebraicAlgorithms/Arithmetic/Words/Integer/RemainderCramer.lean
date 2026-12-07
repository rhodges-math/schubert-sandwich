import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.MatrixWords
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerEvaluation

/-! # Integer determinants for the normalized Cramer row -/

namespace RelativizedClasses

open Matrix Polynomial PolynomialSystems Finset
open scoped Polynomial BigOperators

private noncomputable abbrev ratPolynomial (p : ℤ[X]) : ℚ[X] := p.map (Int.castRingHom ℚ)

private theorem natDegree_ratPolynomial (p : ℤ[X]) : (ratPolynomial p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective p

private noncomputable abbrev remainderActive (p q : ℤ[X]) (degree : ℕ) :=
  remainderCoefficientCount (ratPolynomial p) (ratPolynomial q) degree

/-- The denominator frame retains the original integer coefficient determinant. -/
theorem remainderCramerWordMatrix_denominator (p q : ℤ[X]) (degree size : ℕ)
    (h : remainderActive p q degree ≤ size) :
    ((remainderCramerWordMatrix p q degree (remainderActive p q degree) (remainderActive p q degree)
      size).det : ℚ) = (remainderSylvesterMatrix (ratPolynomial p) (ratPolynomial q)
        degree).det := by
  have he : remainderCramerWordMatrix p q degree (remainderActive p q degree) (remainderActive
    p q degree)
      size = integerRemainderFrame p q degree size := by
    ext i j
    simp [remainderCramerWordMatrix]
  rw [he]
  exact integerRemainderFrame_det p q degree size h

/-- Cramer determinants in the fixed frame agree with those in the active coefficient system. -/
theorem remainderCramerWordMatrix_column (p q : ℤ[X]) (degree size : ℕ)
    (h : remainderActive p q degree ≤ size) (j : Fin (remainderActive p q degree)) :
    ((remainderCramerWordMatrix p q degree (remainderActive p q degree) j.val size).det : ℚ) =
      (remainderSylvesterMatrix (ratPolynomial p) (ratPolynomial q) degree).cramer
        (fun i => if i.val = 0 then 1 else 0) j := by
  let M := remainderSylvesterMatrix (ratPolynomial p) (ratPolynomial q) degree
  let e := fun i : Fin (remainderActive p q degree) => if i.val = 0 then (1 : ℚ) else 0
  let C := remainderCramerWordMatrix p q degree (remainderActive p q degree) j.val size
  have hm := integerRemainderFrame_ratMap p q degree size h
  have hC : C.map (Int.castRingHom ℚ) = (PolynomialSystems.MatrixPadding.identityPad h M).updateCol
    (j.castLE h)
      (PolynomialSystems.MatrixPadding.identityPadColumn h e) := by
    ext row col
    simp only [C, remainderCramerWordMatrix, Matrix.map_apply, j.isLt, true_and,
      Matrix.updateCol_apply,
      Fin.ext_iff, Fin.val_castLE]
    by_cases hj : col.val = j.val
    · rw [ite_eq_left hj, ite_eq_left hj]
      unfold PolynomialSystems.MatrixPadding.identityPadColumn
      by_cases hr : row.val < remainderActive p q degree
      · rw [dite_eq_left hr]
        simp only [e]
        split <;> simp
      · rw [dite_eq_right hr]
        have hn : row.val ≠ 0 := by have hpos := j.isLt; omega
        simp [hn]
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact congrFun (congrFun hm row) col
  change (Int.castRingHom ℚ) C.det = _
  rw [RingHom.map_det]
  change (C.map (Int.castRingHom ℚ)).det = _
  rw [hC, ← Matrix.cramer_apply]
  exact PolynomialSystems.MatrixPadding.cramer_identityPad h M e j

private noncomputable def remainderShiftedTerm (p q : ℤ[X]) (degree k : ℕ) : ℤ[X] :=
  if k < q.natDegree - degree then X ^ k * p else X ^ (k - (q.natDegree - degree)) * q

/-- Give all numerator coefficients with one shared signed determinant denominator. -/
noncomputable def integerRemainderNumerator (p q : ℤ[X]) (degree size : ℕ) : ℤ[X] :=
  ∑ j : Fin (remainderActive p q degree),
    C (remainderCramerWordMatrix p q degree (remainderActive p q degree) j.val size).det *
      remainderShiftedTerm p q degree j.val

private theorem remainderShiftedTerm_eval (p q : ℤ[X]) (degree k : ℕ) (x : ℚ) :
    ((remainderShiftedTerm p q degree k).map (Int.castRingHom ℚ)).eval x =
      if k < (ratPolynomial q).natDegree - degree then x ^ k * (ratPolynomial p).eval x
      else x ^ (k - ((ratPolynomial q).natDegree - degree)) * (ratPolynomial q).eval x := by
  rw [natDegree_ratPolynomial]
  by_cases hk : k < q.natDegree - degree
  · simp [remainderShiftedTerm, hk]
  · simp [remainderShiftedTerm, hk]

/-- The unreduced integer numerator is precisely the monic row multiplied by the common
determinant. -/
theorem integerRemainderNumerator_map (p q : ℤ[X]) (degree size : ℕ)
    (hsize : remainderActive p q degree ≤ size)
    (hdet : (remainderSylvesterMatrix (ratPolynomial p) (ratPolynomial q) degree).det ≠ 0) :
    (integerRemainderNumerator p q degree size).map (Int.castRingHom ℚ) =
      C ((remainderCramerWordMatrix p q degree (remainderActive p q degree) (remainderActive
        p q degree)
        size).det : ℚ) * remainderMonicPolynomial (ratPolynomial p) (ratPolynomial q) degree := by
  apply Polynomial.funext
  intro x
  rw [eval_mul, eval_C, remainderCramerWordMatrix_denominator p q degree size hsize,
    remainderMonicPolynomial_eval_eq_cramer, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  simp only [integerRemainderNumerator, Polynomial.map_sum, Polynomial.map_mul, eval_finsetSum,
    eval_mul, map_C, eval_C, Int.coe_castRingHom, remainderCramerWordMatrix_column p q degree
      size hsize,
    remainderShiftedTerm_eval]

/-- Each numerator coefficient is a dot product of Cramer words with shifted input coefficients. -/
theorem integerRemainderNumerator_coeff (p q : ℤ[X]) (degree size k : ℕ) :
    (integerRemainderNumerator p q degree size).coeff k =
      ∑ j : Fin (remainderActive p q degree),
        (remainderCramerWordMatrix p q degree (remainderActive p q degree) j.val size).det *
          (if j.val < q.natDegree - degree then
            if j.val ≤ k then p.coeff (k - j.val) else 0
          else if j.val - (q.natDegree - degree) ≤ k then
            q.coeff (k - (j.val - (q.natDegree - degree))) else 0) := by
  rw [integerRemainderNumerator, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul]
  congr 1
  unfold remainderShiftedTerm
  by_cases h : j.val < q.natDegree - degree
  · rw [ite_eq_left h, ite_eq_left h, coeff_X_pow_mul']
  · rw [ite_eq_right h, ite_eq_right h, coeff_X_pow_mul']

end RelativizedClasses
