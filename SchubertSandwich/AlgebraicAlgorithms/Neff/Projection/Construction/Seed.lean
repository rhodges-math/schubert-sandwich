import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HandoffBoundary

/-! # Feed a real numerator and its positive denominator into the split stage -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

/-- The real input uses the existing Gaussian packet with zero imaginary coefficients. -/
noncomputable def neffRealSplitSeed (p : Polynomial ℤ) (denominator : ℕ) (hDen : 0 < denominator) :
    GaussianScaledPolynomial :=
  ⟨p.map (Int.castRingHom GaussianNumerator), denominator, hDen⟩

/-- The split seed embeds each input integer as the real part of its numerator coefficient. -/
theorem neffRealSplitSeed_coeff_real (p : Polynomial ℤ) {denominator : ℕ} (hDen : 0 < denominator)
    (j : ℕ) :
    ((neffRealSplitSeed p denominator hDen).numerator.coeff j).re = p.coeff j := by
  simp only [neffRealSplitSeed, coeff_map, Int.coe_castRingHom, QuadraticAlgebra.re_intCast]
  rfl

/-- Every numerator coefficient has zero imaginary part in the real split seed. -/
theorem neffRealSplitSeed_coeff_imag (p : Polynomial ℤ) {denominator : ℕ} (hDen : 0 < denominator)
    (j : ℕ) :
    ((neffRealSplitSeed p denominator hDen).numerator.coeff j).im = 0 := by
  simp only [neffRealSplitSeed, coeff_map, Int.coe_castRingHom, QuadraticAlgebra.im_intCast]

/-- The input degree and bit bounds suffice for storing the split seed at the selected shape. -/
theorem neffRealSplitSeed_fits (s : NeffRealSplitShape) (p : Polynomial ℤ)
    {denominator : ℕ} (hDen : 0 < denominator) (hDegree : p.natDegree ≤ s.budget.initialDegree)
    (hWidth : ∀ j, (p.coeff j).natAbs < 2 ^ s.inputBits) (hDenWidth : denominator < 2 ^
      s.inputBits) :
    s.Fits (neffRealSplitSeed p denominator hDen) := by
  have hMap : ((neffRealSplitSeed p denominator hDen).numerator).natDegree ≤ p.natDegree :=
    natDegree_map_le
  refine ⟨hMap.trans hDegree, hDenWidth, fun j => ?_⟩
  constructor
  · exact neffRealSplitSeed_coeff_imag p hDen j
  · rw [neffRealSplitSeed_coeff_real]
    exact hWidth j

/-- An integral record whose numerator scales a normalized factor represents that factor exactly. -/
theorem neffRealSplitSeed_polynomial (s : NeffRealSplitShape) (p : Polynomial ℤ) (factor
    : Polynomial ℚ)
    {denominator : ℕ} (hDen : 0 < denominator)
    (hDegree : factor.natDegree ≤ s.budget.initialDegree)
    (hScale : p.map (Int.castRingHom ℚ) = C (denominator : ℚ) * factor) :
    s.polynomial (neffRealSplitSeed p denominator hDen) = factor := by
  ext j
  have hCoeff := congrArg (fun f : Polynomial ℚ => f.coeff j) hScale
  simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at hCoeff
  have hValue : ((neffRealSplitSeed p denominator hDen).readCoeff j).value.re = factor.coeff j := by
    change (((neffRealSplitSeed p denominator hDen).numerator.coeff j).re : ℚ) /
      (denominator : ℚ) = _
    rw [neffRealSplitSeed_coeff_real, hCoeff, mul_comm]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hDen.ne')
  rw [NeffRealSplitShape.polynomial, finsetSum_coeff]
  by_cases hj : j ≤ s.budget.initialDegree
  · let i : Fin (s.budget.initialDegree + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [Finset.sum_eq_single i]
    · change (monomial j ((neffRealSplitSeed p denominator hDen).readCoeff j).value.re).coeff j = _
      rw [coeff_monomial_same, hValue]
    · intro k _ hk
      apply coeff_monomial_of_ne
      exact fun h => hk (Fin.ext h.symm)
    · exact fun hi => False.elim (hi (Finset.mem_univ i))
  · rw [coeff_eq_zero_of_natDegree_lt (hDegree.trans_lt (Nat.lt_of_not_ge hj))]
    apply Finset.sum_eq_zero
    intro k _
    apply coeff_monomial_of_ne
    exact fun h => hj (h ▸ (Nat.le_of_lt_succ k.isLt))

end RelativizedClasses
