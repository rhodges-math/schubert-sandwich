import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Division
import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegreeOperations
import SchubertSandwich.PolynomialSystems.Elimination.UnivariateMagnitude

/-! # Degree and coefficient bounds for the symbolic Cramer frames -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial Matrix BigOperators

variable {R : Type*} [CommRing R]

private theorem cramer_degree_le (D : DegreeMeasure R) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (v : ι → R) (j : ι) (B : ℕ)
    (hA : ∀ i k, D.degree (A i k) ≤ B) (hv : ∀ i, D.degree (v i) ≤ B) :
    D.degree (A.cramer v j) ≤ Fintype.card ι * B := by
  rw [Matrix.cramer_apply]
  apply D.degree_det_le
  intro i k
  rw [Matrix.updateCol_apply]
  split
  · exact hv i
  · exact hA i k

private theorem cramer_weight_le (D : MagnitudeMeasure R) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (v : ι → R) (j : ι) (B : ℕ)
    (hA : ∀ i k, D.weight (A i k) ≤ B) (hv : ∀ i, D.weight (v i) ≤ B) :
    D.weight (A.cramer v j) ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.cramer_apply]
  apply D.weight_det_le
  intro i k
  rw [Matrix.updateCol_apply]
  split
  · exact hv i
  · exact hA i k

private theorem sturmFrame_entry_degree (D : DegreeMeasure R) (p q : R[X]) (m n j B : ℕ)
    (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B)
    (i k : Fin (symbolicSturmSize m n j)) :
    D.degree (symbolicSturmMatrix p q m n j i k) ≤ B := by
  simp only [symbolicSturmMatrix, Matrix.of_apply]
  split <;> split
  · exact (D.polyCoeff_degree_le p _).trans hp
  · rw [D.degree_zero]; exact Nat.zero_le _
  · exact (D.polyCoeff_degree_le q _).trans hq
  · rw [D.degree_zero]; exact Nat.zero_le _

/-- A degree pivot has degree at most the frame order times the input bound. -/
theorem symbolicSturmDet_degree_le (D : DegreeMeasure R) (p q : R[X]) (m n j B : ℕ)
    (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B) :
    D.degree (symbolicSturmMatrix p q m n j).det ≤ symbolicSturmSize m n j * B := by
  simpa only [Fintype.card_fin] using
    D.degree_det_le (symbolicSturmMatrix p q m n j) B (sturmFrame_entry_degree D p q m n j B hp hq)

/-- The Cramer numerator uses one additional coefficient factor. -/
theorem symbolicSturmNumerator_degree_le (D : DegreeMeasure R) (p q : R[X]) (m n j B : ℕ)
    (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B) :
    D.polyCoeffDegree (symbolicSturmNumerator p q m n j) ≤ (symbolicSturmSize m n j + 1) * B := by
  unfold symbolicSturmNumerator
  apply D.polyCoefficients.degree_sum_le
  intro k _
  apply (D.polyCoefficients.degree_mul _ _).trans
  rw [Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add
  · apply (D.polyCoeffDegree_const_le _).trans
    simpa only [Fintype.card_fin] using
      cramer_degree_le D (symbolicSturmMatrix p q m n j) (symbolicSturmUnit _) k B
        (sturmFrame_entry_degree D p q m n j B hp hq) (by
          intro i
          unfold symbolicSturmUnit
          split
          · rw [D.degree_one]; exact Nat.zero_le _
          · rw [D.degree_zero]; exact Nat.zero_le _)
  · have hx (r : ℕ) : D.polyCoeffDegree (X ^ r : R[X]) ≤ 0 := by
      have h := D.polyCoefficients.degree_pow (X : R[X]) r
      change D.polyCoeffDegree (X ^ r : R[X]) ≤ r * D.polyCoeffDegree (X : R[X]) at h
      simpa only [D.polyCoeffDegree_X, Nat.mul_zero] using h
    unfold symbolicSturmShift
    split
    · exact (D.polyCoefficients.degree_mul _ _).trans
        ((Nat.add_le_add (hx _) hp).trans_eq (Nat.zero_add B))
    · exact (D.polyCoefficients.degree_mul _ _).trans
        ((Nat.add_le_add (hx _) hq).trans_eq (Nat.zero_add B))

private theorem sturmFrame_entry_weight (D : MagnitudeMeasure R) (p q : R[X]) (m n j B : ℕ)
    (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B)
    (i k : Fin (symbolicSturmSize m n j)) :
    D.weight (symbolicSturmMatrix p q m n j i k) ≤ B := by
  simp only [symbolicSturmMatrix, Matrix.of_apply]
  split <;> split
  · exact (D.polyWeight_coeff_le p _).trans hp
  · rw [D.weight_zero]; exact Nat.zero_le _
  · exact (D.polyWeight_coeff_le q _).trans hq
  · rw [D.weight_zero]; exact Nat.zero_le _

/-- Determinant height is bounded by the number and sizes of its terms. -/
theorem symbolicSturmDet_weight_le (D : MagnitudeMeasure R) (p q : R[X]) (m n j B : ℕ)
    (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B) :
    D.weight (symbolicSturmMatrix p q m n j).det ≤
      (symbolicSturmSize m n j).factorial * B ^ symbolicSturmSize m n j := by
  simpa only [Fintype.card_fin] using
    D.weight_det_le (symbolicSturmMatrix p q m n j) B (sturmFrame_entry_weight D p q m n j B hp hq)

/-- Each monic-row numerator is a sum of one shifted polynomial per column. -/
theorem symbolicSturmNumerator_weight_le (D : MagnitudeMeasure R) (p q : R[X]) (m n j B : ℕ)
    (hB : 1 ≤ B) (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B) :
    let s := symbolicSturmSize m n j
    D.polyCoefficients.weight (symbolicSturmNumerator p q m n j) ≤ s * (s.factorial * B ^ s
      * B) := by
  intro s
  unfold symbolicSturmNumerator
  apply (D.polyCoefficients.weight_sum_le _ _).trans
  rw [show s * (s.factorial * B ^ s * B) = ∑ _i : Fin s, s.factorial * B ^ s * B from by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]]
  apply Finset.sum_le_sum
  intro k _
  apply (D.polyCoefficients.weight_mul _ _).trans
  apply Nat.mul_le_mul
  · rw [D.polyWeight_C]
    simpa only [Fintype.card_fin] using
      cramer_weight_le D (symbolicSturmMatrix p q m n j) (symbolicSturmUnit _) k B
        (sturmFrame_entry_weight D p q m n j B hp hq) (by
          intro i
          unfold symbolicSturmUnit
          split
          · rw [D.weight_one]; exact hB
          · rw [D.weight_zero]; exact Nat.zero_le _)
  · have hx (r : ℕ) : D.polyCoefficients.weight (X ^ r : R[X]) ≤ 1 := by
      exact (D.polyCoefficients.weight_pow_le _ _).trans_eq (by rw [D.polyWeight_X, one_pow])
    unfold symbolicSturmShift
    split
    · exact (D.polyCoefficients.weight_mul _ _).trans
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul (hx _) hp)
    · exact (D.polyCoefficients.weight_mul _ _).trans
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul (hx _) hq)

/-- The quotient numerator requires one determinant per coefficient. -/
theorem symbolicSturmQuotient_degree_le (D : DegreeMeasure R) (p q : R[X]) (m n B : ℕ)
    (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B) :
    D.polyCoeffDegree (symbolicSturmQuotient p q m n) ≤ (m - n + 1) * B := by
  let width := m - n + 1
  let A := symbolicSturmQuotientMatrix q n width
  let v := fun i : Fin width => p.coeff (n + i.val)
  have hA (i k : Fin width) : D.degree (A i k) ≤ B := by
    simp only [A, symbolicSturmQuotientMatrix, Matrix.of_apply]
    split
    · exact (D.polyCoeff_degree_le q _).trans hq
    · rw [D.degree_zero]; exact Nat.zero_le _
  have hv (i : Fin width) : D.degree (v i) ≤ B := (D.polyCoeff_degree_le p _).trans hp
  unfold symbolicSturmQuotient
  apply D.polyCoefficients.degree_sum_le
  intro j _
  apply (D.polyCoeffDegree_le_iff _ _).mpr
  intro k
  rw [coeff_monomial]
  split
  · simpa only [Fintype.card_fin] using cramer_degree_le D A v j B hA hv
  · rw [D.degree_zero]; exact Nat.zero_le _

/-- The symbolic divisor has coefficient degree at most the input bound times the triangular matrix
width. -/
theorem symbolicSturmDivisor_degree_le (D : DegreeMeasure R) (q : R[X]) (m n B : ℕ)
    (hq : D.polyCoeffDegree q ≤ B) :
    D.degree (symbolicSturmDivisor q m n) ≤ (m - n + 1) * B :=
  (D.degree_pow _ _).trans (Nat.mul_le_mul_left _ ((D.polyCoeff_degree_le q _).trans hq))

/-- The symbolic remainder's coefficient degree is bounded by the common input bound times one plus
the triangular width. -/
theorem symbolicSturmRemainder_degree_le (D : DegreeMeasure R) (p q : R[X]) (m n B : ℕ)
    (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B) :
    D.polyCoeffDegree (symbolicSturmRemainder p q m n) ≤ (m - n + 1) * B + B := by
  unfold symbolicSturmRemainder
  apply (D.polyCoefficients.degree_sub _ _).trans
  apply max_le
  · exact (D.polyCoefficients.degree_mul _ _).trans (Nat.add_le_add
      ((D.polyCoeffDegree_const_le _).trans (symbolicSturmDivisor_degree_le D q m n B hq)) hp)
  · exact (D.polyCoefficients.degree_mul _ _).trans (Nat.add_le_add
      (symbolicSturmQuotient_degree_le D p q m n B hp hq) hq)

/-- The same triangular system has the factorial height bound of its Cramer determinants. -/
theorem symbolicSturmQuotient_weight_le (D : MagnitudeMeasure R) (p q : R[X]) (m n B : ℕ)
    (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B) :
    let width := m - n + 1
    D.polyCoefficients.weight (symbolicSturmQuotient p q m n) ≤
      width * (width.factorial * B ^ width) := by
  intro width
  let A := symbolicSturmQuotientMatrix q n width
  let v := fun i : Fin width => p.coeff (n + i.val)
  have hA (i k : Fin width) : D.weight (A i k) ≤ B := by
    simp only [A, symbolicSturmQuotientMatrix, Matrix.of_apply]
    split
    · exact (D.polyWeight_coeff_le q _).trans hq
    · rw [D.weight_zero]; exact Nat.zero_le _
  have hv (i : Fin width) : D.weight (v i) ≤ B := (D.polyWeight_coeff_le p _).trans hp
  unfold symbolicSturmQuotient
  apply (D.polyCoefficients.weight_sum_le _ _).trans
  rw [show width * (width.factorial * B ^ width) =
      ∑ _i : Fin width, width.factorial * B ^ width from by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]]
  apply Finset.sum_le_sum
  intro j _
  rw [D.polyWeight_monomial]
  simpa only [Fintype.card_fin] using cramer_weight_le D A v j B hA hv

/-- The divisor weight is bounded by the input weight raised to the triangular width. -/
theorem symbolicSturmDivisor_weight_le (D : MagnitudeMeasure R) (q : R[X]) (m n B : ℕ)
    (hq : D.polyCoefficients.weight q ≤ B) :
    D.weight (symbolicSturmDivisor q m n) ≤ B ^ (m - n + 1) :=
  (D.weight_pow_le _ _).trans (Nat.pow_le_pow_left ((D.polyWeight_coeff_le q _).trans hq) _)

/-- The symbolic remainder's weight is bounded by the input weight times the sum of the divisor and
Cramer quotient bounds. -/
theorem symbolicSturmRemainder_weight_le (D : MagnitudeMeasure R) (p q : R[X]) (m n B : ℕ)
    (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B) :
    let width := m - n + 1
    D.polyCoefficients.weight (symbolicSturmRemainder p q m n) ≤
      B ^ width * B + (width * (width.factorial * B ^ width)) * B := by
  intro width
  unfold symbolicSturmRemainder
  apply (D.polyCoefficients.weight_sub_le _ _).trans
  apply Nat.add_le_add
  · exact (D.polyCoefficients.weight_mul _ _).trans (Nat.mul_le_mul
      ((D.polyWeight_C _).le.trans (symbolicSturmDivisor_weight_le D q m n B hq)) hp)
  · exact (D.polyCoefficients.weight_mul _ _).trans (Nat.mul_le_mul
      (symbolicSturmQuotient_weight_le D p q m n B hp hq) hq)

/-- The common-denominator representation can retain degrees that vanish
after specialization. The shift length bounds those degrees before the scan. -/
theorem natDegree_symbolicSturmNumerator_le (p q : R[X]) (m n j : ℕ) :
    (symbolicSturmNumerator p q m n j).natDegree ≤
      symbolicSturmSize m n j + max p.natDegree q.natDegree := by
  unfold symbolicSturmNumerator
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply (natDegree_C_mul_le _ _).trans
  unfold symbolicSturmShift
  split
  · exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_X_pow_le _).trans k.isLt.le) (le_max_left _ _))
  · exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_X_pow_le _).trans ((Nat.sub_le _ _).trans k.isLt.le)) (le_max_right _ _))

/-- The symbolic quotient has degree at most the difference of the tagged input degrees. -/
theorem natDegree_symbolicSturmQuotient_le (p q : R[X]) (m n : ℕ) :
    (symbolicSturmQuotient p q m n).natDegree ≤ m - n := by
  unfold symbolicSturmQuotient
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)

/-- The symbolic remainder degree is bounded by the maximum of the dividend degree and the quotient
bound plus the divisor degree. -/
theorem natDegree_symbolicSturmRemainder_le (p q : R[X]) (m n : ℕ) :
    (symbolicSturmRemainder p q m n).natDegree ≤ max p.natDegree (m - n + q.natDegree) := by
  unfold symbolicSturmRemainder
  exact (natDegree_sub_le _ _).trans (max_le_max (natDegree_C_mul_le _ _)
    (natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_symbolicSturmQuotient_le p q m n) _)))

end PolynomialSystems
