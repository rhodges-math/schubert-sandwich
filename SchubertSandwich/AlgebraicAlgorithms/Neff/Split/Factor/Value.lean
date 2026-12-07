import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Contents

/-! # Factors layer: the child's value and coefficient bounds

`factorChild F k prec` represents `roundPolynomialDyadic F prec` when `deg F ≤ k`; its real
numerators are the floors `⌊2^prec · F_j⌋` and its imaginary parts vanish. At a valid node the
child polynomial is the budgeted factor `(b.atDegree d).evaluateFactor P s side`. -/

namespace RelativizedClasses

open Complex Complexity PolynomialSystems Polynomial

/-- Decoding the child record gives the dyadically rounded polynomial over the Gaussian
rationals. -/
theorem factorChild_value (F : ℚ[X]) (k prec : ℕ) (hF : F.natDegree ≤ k) :
    (factorChild F k prec).value = (roundPolynomialDyadic F prec).map (algebraMap ℚ
      GaussianRational) := by
  ext j : 1
  rw [GaussianScaledPolynomial.coeff_value, coeff_map, roundPolynomialDyadic_coeff]
  have hc := factorChildNumerator_coeff F k prec j
  by_cases hj : j ≤ k
  · rw [ite_eq_left hj] at hc
    apply QuadraticAlgebra.ext
    · simp only [GaussianFraction.value, GaussianScaledPolynomial.readCoeff, factorChild, hc,
        QuadraticAlgebra.algebraMap_re, rationalDyadicFloor]
      rw [mul_comm]
      push_cast
      rfl
    · simp only [GaussianFraction.value, GaussianScaledPolynomial.readCoeff, factorChild, hc,
        QuadraticAlgebra.algebraMap_im, Int.cast_zero, zero_div]
  · rw [ite_eq_right hj] at hc
    have hF0 : F.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hF0, rationalDyadicFloor_zero, map_zero]
    apply QuadraticAlgebra.ext
    · simp only [GaussianFraction.value, GaussianScaledPolynomial.readCoeff, factorChild, hc,
        QuadraticAlgebra.re_zero, Int.cast_zero, zero_div]
    · simp only [GaussianFraction.value, GaussianScaledPolynomial.readCoeff, factorChild, hc,
        QuadraticAlgebra.im_zero, Int.cast_zero, zero_div]

/-- The rounded child has real numerator coefficients. -/
theorem factorChild_im (F : ℚ[X]) (k prec j : ℕ) : ((factorChild F k prec).numerator.coeff
    j).im = 0 := by
  change ((factorChildNumerator F k prec).coeff j).im = 0
  rw [factorChildNumerator_coeff]
  split_ifs
  · rfl
  · rfl

/-- The numerator of the rounded child has at most the requested degree. -/
theorem factorChild_natDegree (F : ℚ[X]) (k prec : ℕ) : (factorChild F k prec).numerator.natDegree
    ≤ k := by
  change (factorChildNumerator F k prec).natDegree ≤ k
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [factorChildNumerator_coeff, ite_eq_right (by omega)]

/-- A real numerator coefficient is the scaled floor within the degree bound and zero above it. -/
theorem factorChild_re (F : ℚ[X]) (k prec j : ℕ) :
    ((factorChild F k prec).numerator.coeff j).re = if j ≤ k then ⌊(2 : ℚ) ^ prec * F.coeff
      j⌋ else 0 := by
  change ((factorChildNumerator F k prec).coeff j).re = _
  rw [factorChildNumerator_coeff]
  split_ifs
  · rfl
  · rfl

/-- A monic factor of degree `k` rounds to a monic polynomial of degree `k`. -/
theorem factor_round_natDegree {F : ℚ[X]} {k : ℕ} (hF : F.Monic) (hk : F.natDegree = k) (prec : ℕ) :
    (roundPolynomialDyadic F prec).natDegree = k := by
  have hc : (roundPolynomialDyadic F prec).coeff k = 1 := by
    rw [roundPolynomialDyadic_coeff, ← hk, ← Polynomial.leadingCoeff, hF.leadingCoeff,
      rationalDyadicFloor_one]
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [hc]; exact one_ne_zero)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [roundPolynomialDyadic_coeff, coeff_eq_zero_of_natDegree_lt (by omega),
    rationalDyadicFloor_zero]

/-- The node envelope stays within the dyadic cap. -/
theorem factor_nodeRadius_le {b : NeffRecursionBudget} {radius separation : ℝ}
    (hguard : b.Guard radius separation) (n : ℕ) :
    b.nodeRadius radius n ≤ (2 : ℝ) ^ b.radiusBits := by
  have he : 0 ≤ b.error := by unfold NeffRecursionBudget.error; positivity
  have hc : (0 : ℝ) ≤ 16 * (1 / 2 : ℝ) ^ b.clearanceBits := by positivity
  have hn : ((b.initialDegree - n : ℕ) : ℝ) ≤ (b.initialDegree : ℝ) := by
    exact_mod_cast (Nat.sub_le b.initialDegree n)
  have h1 := mul_le_mul_of_nonneg_right hn he
  have h2 := hguard.radius_room
  unfold NeffRecursionBudget.nodeRadius
  linarith

/-- The children of a split valid node are valid, of degree at most the node's. -/
theorem factor_child_valid {b : NeffRecursionBudget} {radius separation : ℝ}
    (hguard : b.Guard radius separation) {P : ℚ[X]} (hP : b.Valid radius separation P)
    (hdeg : 2 ≤ P.natDegree) {s : RationalNeffSplit}
    (hsel : (b.atDegree P.natDegree).select P = some s) (side : Bool) :
    b.Valid radius separation ((b.atDegree P.natDegree).evaluateFactor P s side) ∧
      ((b.atDegree P.natDegree).evaluateFactor P s side).natDegree ≤ P.natDegree := by
  obtain ⟨h1, h2, h3, h4, _⟩ := b.split_step hguard hP hdeg
  have hsplit : b.split P = ((b.atDegree P.natDegree).evaluateFactor P s false,
      (b.atDegree P.natDegree).evaluateFactor P s true) := by
    unfold NeffRecursionBudget.split NeffPanelBudget.split
    rw [hsel]
  rw [hsplit] at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4
  cases side
  · exact ⟨h1, by omega⟩
  · exact ⟨h2, by omega⟩

end RelativizedClasses
