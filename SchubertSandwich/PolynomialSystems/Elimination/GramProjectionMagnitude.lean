import SchubertSandwich.PolynomialSystems.Elimination.ProjectionTestMagnitude

/-! # Magnitude bounds for the Sylvester Gram coefficients -/

namespace PolynomialSystems

open MvPolynomial Polynomial Matrix
variable {K : Type*} [CommRing K] {m n d : ℕ}

private theorem sylvesterGramCoeff_weight_le (D : MagnitudeMeasure K) (p q : Polynomial K)
    (a b k B : ℕ) (hp : D.polyCoefficients.weight p ≤ B) (hq : D.polyCoefficients.weight q ≤ B) :
    D.weight (sylvesterGramCoeff p q a b k) ≤ (a + b).factorial * (1 + (a + b) * B ^ 2) ^ (a + b)
      := by
  let S := p.sylvester q a b
  have h₀ : D.weight 0 ≤ B := D.weight_zero.le.trans (Nat.zero_le _)
  have hS (i j : Fin (a + b)) : D.weight (S i j) ≤ B := by
    induction j using Fin.addCases <;>
      simp only [S, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    all_goals split
    · exact (D.polyWeight_coeff_le _ _).trans hq
    · exact h₀
    · exact (D.polyWeight_coeff_le _ _).trans hp
    · exact h₀
  let G := S.transpose * S
  have hG (i j : Fin (a + b)) : D.weight (G i j) ≤ (a + b) * B ^ 2 := by
    rw [show G i j = ∑ t, S t i * S t j from rfl]
    calc
      _ ≤ ∑ t, D.weight (S t i * S t j) := D.weight_sum_le _ _
      _ ≤ ∑ _ : Fin (a + b), B ^ 2 := Finset.sum_le_sum (fun t _ =>
        (D.weight_mul _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul (hS t i) (hS t j)))
      _ = _ := by simp
  let E := D.polyCoefficients
  have hEntries (i j : Fin (a + b)) : E.weight (G.charmatrix i j) ≤ 1 + (a + b) * B ^ 2 := by
    rw [charmatrix_apply]
    apply (E.weight_sub_le _ _).trans
    apply Nat.add_le_add
    · rw [diagonal_apply]
      split
      · exact D.polyWeight_X.le
      · exact E.weight_zero.le.trans (Nat.zero_le _)
    · rw [D.polyWeight_C]
      exact hG i j
  apply (D.polyWeight_coeff_le _ _).trans
  change E.weight G.charmatrix.det ≤ _
  simpa only [Fintype.card_fin] using E.weight_det_le G.charmatrix (1 + (a + b) * B ^ 2) hEntries

/-- This bounds the weight of coefficient tests and Gram determinant tests together. -/
abbrev samplingProjectionWeight (n d A B : ℕ) : ℕ :=
  let C := sampleFactorBound n d + sampleTestDegreeBound n d
  let T := samplingTestWeight n d A B
  T + C.factorial * (1 + C * T ^ 2) ^ C

/-- Every projected test satisfies the common weight bound. -/
theorem samplingProjectionTest_weight_le (D : MagnitudeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (A B : ℕ)
    (hA : (D.mvCoefficients (Option (Fin n))).weight (sampleResultantCoefficient g s) ≤ A)
    (hg : ∀ i, (D.mvCoefficients (Fin n)).weight (g i) ≤ B) (addr : SamplingProjectionAddress m n
      d) :
    D.weight (samplingProjectionTest g s addr) ≤ samplingProjectionWeight n d A B := by
  let T := samplingTestWeight n d A B
  let C := sampleFactorBound n d + sampleTestDegreeBound n d
  have hp : D.polyCoefficients.weight (sampleParameterPolynomial g s) ≤ T := by
    apply (sampleParameterPolynomial_weight_le D g s A hA).trans
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_right _ _)
  have hT := samplingTestPolynomial_weight_le D g s A B hA hg
  cases addr with
  | parameterCoeff k =>
    exact (D.polyWeight_coeff_le _ _).trans (hp.trans (Nat.le_add_right _ _))
  | testCoeff a k =>
    exact (D.polyWeight_coeff_le _ _).trans ((hT a).trans (Nat.le_add_right _ _))
  | gramCoeff a i j k =>
    apply (sylvesterGramCoeff_weight_le D _ _ _ _ _ T hp (hT a)).trans
    have hc : i.val + j.val ≤ C :=
      Nat.add_le_add (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    have hNX : (i.val + j.val).factorial * (1 + (i.val + j.val) * T ^ 2) ^ (i.val + j.val) ≤
        C.factorial * (1 + C * T ^ 2) ^ C := by
      apply Nat.mul_le_mul (Nat.factorial_le hc)
      exact (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) _).trans
        (Nat.pow_le_pow_right (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 _)) hc)
    exact hNX.trans (Nat.le_add_left _ _)

end PolynomialSystems
