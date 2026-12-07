import SchubertSandwich.PolynomialSystems.Elimination.SamplingChartBaseDegree

/-! # Base degree of every coefficient and Gram test in one projection -/

namespace PolynomialSystems

open MvPolynomial Matrix Polynomial

variable {K : Type*} [CommRing K] {m n d : ℕ}

/-- Forming the Gram matrix doubles the base degree. The characteristic
determinant multiplies that bound by its matrix size. -/
theorem sylvesterGramCoeff_baseDegree_le (D : DegreeMeasure K) (p q : Polynomial K)
    (a b k B : ℕ) (hp : D.polyCoeffDegree p ≤ B) (hq : D.polyCoeffDegree q ≤ B) :
    D.degree (sylvesterGramCoeff p q a b k) ≤ (a + b) * (2 * B) := by
  let S := p.sylvester q a b
  have hS (i j : Fin (a + b)) : D.degree (S i j) ≤ B := by
    induction j using Fin.addCases <;>
      simp only [S, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    all_goals split
    · exact (D.polyCoeff_degree_le _ _).trans hq
    · exact D.degree_zero.le.trans (Nat.zero_le _)
    · exact (D.polyCoeff_degree_le _ _).trans hp
    · exact D.degree_zero.le.trans (Nat.zero_le _)
  let G := S.transpose * S
  have hG (i j : Fin (a + b)) : D.degree (G i j) ≤ 2 * B := by
    rw [show G i j = ∑ k, S k i * S k j from rfl, Nat.two_mul]
    apply D.degree_sum_le
    intro k _
    exact (D.degree_mul _ _).trans (Nat.add_le_add (hS k i) (hS k j))
  let E := D.polyCoefficients
  have hEntries (i j : Fin (a + b)) : E.degree (G.charmatrix i j) ≤ 2 * B := by
    rw [charmatrix_apply]
    apply (E.degree_sub _ _).trans
    apply max_le
    · rw [diagonal_apply]
      split
      · exact D.polyCoeffDegree_X.le.trans (Nat.zero_le _)
      · exact E.degree_zero.le.trans (Nat.zero_le _)
    · exact (D.polyCoeffDegree_const_le _).trans (hG i j)
  apply (D.polyCoeff_degree_le _ _).trans
  change E.degree G.charmatrix.det ≤ _
  simpa only [Fintype.card_fin] using E.degree_det_le G.charmatrix (2 * B) hEntries

/-- The auxiliary tests allow the chart-coordinate degree and the input-test degree. -/
abbrev samplingTestBaseDegree (n d B : ℕ) : ℕ := B + (d + 1) * sampleBaseDegreeBound n d B

/-- All three auxiliary test families satisfy the same base-coordinate degree cap. -/
theorem samplingTestPolynomial_baseDegree_le (D : DegreeMeasure K) (g : Fin m → MvPolynomial (Fin
  n) K)
    (s : SamplingShape m n d) (B : ℕ) (hg : ∀ i, D.mvCoeffDegree (g i) ≤ B)
    (target : SamplingTestTarget m) :
    D.polyCoeffDegree (samplingTestPolynomial g s target) ≤ samplingTestBaseDegree n d B := by
  have hCap : sampleBaseDegreeBound n d B ≤ samplingTestBaseDegree n d B :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  rcases target with _ | (_ | i)
  · exact (D.polyCoeffDegree_derivative_le _).trans ((sampleParameterPolynomial_baseDegree_le D g
    s B hg).trans hCap)
  · exact (sampleChartCoordinates_baseDegree_le D g s B hg none).trans hCap
  · exact (sampleChartTest_baseDegree_le D g s B hg i).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)

/-- This bound allows for the size and entries of the Sylvester Gram determinants. -/
abbrev samplingProjectionBaseDegree (n d B : ℕ) : ℕ :=
  (sampleFactorBound n d + sampleTestDegreeBound n d + 1) * (2 * samplingTestBaseDegree n d B)

/-- Every projected test has base degree within the common cap. -/
theorem samplingProjectionTest_baseDegree_le (D : DegreeMeasure K) (g : Fin m → MvPolynomial (Fin
  n) K)
    (s : SamplingShape m n d) (B : ℕ) (hg : ∀ i, D.mvCoeffDegree (g i) ≤ B)
    (addr : SamplingProjectionAddress m n d) :
    D.degree (samplingProjectionTest g s addr) ≤ samplingProjectionBaseDegree n d B := by
  have hB : samplingTestBaseDegree n d B ≤ samplingProjectionBaseDegree n d B :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hA : sampleBaseDegreeBound n d B ≤ samplingTestBaseDegree n d B :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  cases addr with
  | parameterCoeff k =>
    exact (D.polyCoeff_degree_le _ _).trans ((sampleParameterPolynomial_baseDegree_le D g s B
      hg).trans (hA.trans hB))
  | testCoeff a k =>
    exact (D.polyCoeff_degree_le _ _).trans ((samplingTestPolynomial_baseDegree_le D g s B hg
      a).trans hB)
  | gramCoeff a i j k =>
    apply (sylvesterGramCoeff_baseDegree_le D _ _ _ _ _ _
      ((sampleParameterPolynomial_baseDegree_le D g s B hg).trans hA)
      (samplingTestPolynomial_baseDegree_le D g s B hg a)).trans
    exact Nat.mul_le_mul_right _ ((Nat.add_le_add (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ
      j.isLt)).trans
      (Nat.le_succ _))

end PolynomialSystems
