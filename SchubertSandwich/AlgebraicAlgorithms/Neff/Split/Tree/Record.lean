import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Interface
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero

/-! # Reading node records: coefficient words, the denominator word, the root record -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- One bit of a real coefficient word of a polynomial record. -/
theorem scaledPolynomialRecordBits_real {q : ℕ} (rec : GaussianScaledPolynomial)
    (j b : Fin (2 ^ q)) :
    scaledPolynomialRecordBits (q := q) rec ⟨j.val * 2 ^ q + b.val, by
      have h := block_address_lt j b
      simp only [scaledPolynomialRecordWidth, gaussianCoefficientCapacity]
      omega⟩ =
      modularBit (((rec.numerator.coeff j.val).re : ℤ) : ZMod (2 ^ (2 ^ q))) b := by
  have hlt : j.val * 2 ^ q + b.val < gaussianCoefficientCapacity q := by
    have h := block_address_lt j b
    simp only [gaussianCoefficientCapacity]
    omega
  have h1 := polynomialWithDenominatorBits_numerator
    (rec.numerator.map (gaussianWordReduction q)) (rec.denominator : ZMod (2 ^ (2 ^ q)))
    ⟨j.val * 2 ^ q + b.val, hlt⟩
  have h2 := gaussianPolynomialBits_at (rec.numerator.map (gaussianWordReduction q)) false
    ⟨j.val * 2 ^ q + b.val, block_address_lt j b⟩
  unfold scaledPolynomialRecordBits
  refine (congrArg _ (Fin.ext rfl)).trans (h1.trans ?_)
  refine (congrArg _ (Fin.ext ?_)).trans h2 |>.trans ?_
  · simp
  · simp only [polynomialPrefixBits,
    PolynomialSystems.QuadraticComponents.coeff_componentPolynomial,
      PolynomialSystems.QuadraticComponents.component_false, Polynomial.coeff_map,
        gaussianWordReduction_re,
      block_address_div j b]
    congr 1
    exact Fin.ext (block_address_mod j b)

/-- One bit of the denominator word of a polynomial record. -/
theorem scaledPolynomialRecordBits_denominator {q : ℕ} (rec : GaussianScaledPolynomial)
    (b : Fin (2 ^ q)) :
    scaledPolynomialRecordBits (q := q) rec ⟨gaussianCoefficientCapacity q + b.val,
      Nat.add_lt_add_left b.isLt _⟩ =
      modularBit ((rec.denominator : ℕ) : ZMod (2 ^ (2 ^ q))) b :=
  polynomialDenominatorBits_read _ _ b

/-- The real part of a read coefficient. -/
theorem GaussianScaledPolynomial.readCoeff_value_re (rec : GaussianScaledPolynomial) (j : ℕ) :
    (rec.readCoeff j).value.re = ((rec.numerator.coeff j).re : ℚ) / rec.denominator := rfl

/-- The node polynomial vanishes at a coefficient exactly when its real numerator does. -/
theorem NeffNodeRecord.coeff_eq_zero_iff {degree bound : ℕ} {rec : GaussianScaledPolynomial}
    {P : ℚ[X]} (h : NeffNodeRecord degree bound rec P) (j : ℕ) :
    P.coeff j = 0 ↔ (rec.numerator.coeff j).re = 0 := by
  rw [← h.coeff_eq j, GaussianScaledPolynomial.readCoeff_value_re]
  have hd : (rec.denominator : ℚ) ≠ 0 := by exact_mod_cast rec.denominator_pos.ne'
  rw [div_eq_zero_iff, or_iff_left hd, Int.cast_eq_zero]

/-- The node polynomial's degree is at most the record's numerator degree. -/
theorem NeffNodeRecord.natDegree_le' {degree bound : ℕ} {rec : GaussianScaledPolynomial}
    {P : ℚ[X]} (h : NeffNodeRecord degree bound rec P) : P.natDegree ≤ degree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [h.coeff_eq_zero_iff]
  have hj' : degree < j := by exact_mod_cast hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.natDegree_le.trans_lt hj')]
  rfl

/-- Coefficients of the interpreted input polynomial. -/
theorem NeffRealSplitShape.polynomial_coeff (s : NeffRealSplitShape) (p : GaussianScaledPolynomial)
    (j : ℕ) :
    (s.polynomial p).coeff j = if j ≤ s.budget.initialDegree then (p.readCoeff j).value.re
      else 0 := by
  classical
  unfold NeffRealSplitShape.polynomial
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hj : j ≤ s.budget.initialDegree
  · rw [ite_eq_left hj, Finset.sum_eq_single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin
    (s.budget.initialDegree + 1))]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro he
      exact hb (Fin.ext he)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    intro he
    have := b.isLt
    omega

/-- The input record represents the interpreted input polynomial. -/
theorem NeffRealSplitShape.root_record (s : NeffRealSplitShape) {p : GaussianScaledPolynomial}
    (hp : s.Fits p) {bound : ℕ} (hb : s.inputBits ≤ bound) :
    NeffNodeRecord s.budget.initialDegree bound p (s.polynomial p) where
  imag_zero j := (hp.2.2 j).1
  coeff_eq j := by
    rw [s.polynomial_coeff]
    split
    · rfl
    · rename_i hj
      rw [GaussianScaledPolynomial.readCoeff_value_re,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (Nat.lt_of_not_le hj))]
      simp
  natDegree_le := hp.1
  real_lt j := (hp.2.2 j).2.trans_le (Nat.pow_le_pow_right (by decide) hb)
  denominator_lt := hp.2.1.trans_le (Nat.pow_le_pow_right (by decide) hb)

/-- Real numerators of a record with `bound < 2 ^ q` fit a signed word. -/
theorem NeffNodeRecord.real_fits {degree bound q : ℕ} {rec : GaussianScaledPolynomial}
    {P : ℚ[X]} (h : NeffNodeRecord degree bound rec P) (hq : bound < 2 ^ q) (j : ℕ) :
    signedWordFits (2 ^ q) (rec.numerator.coeff j).re := by
  have hlt := h.real_lt j
  have hpow : (2 : ℤ) ^ bound ≤ 2 ^ (2 ^ q - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have habs : |(rec.numerator.coeff j).re| < 2 ^ bound := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hlt
  unfold signedWordFits
  constructor <;> [linarith [neg_abs_le (rec.numerator.coeff j).re]; linarith [le_abs_self
    (rec.numerator.coeff j).re]]

/-- A real numerator word has a set bit exactly when the coefficient of the node is nonzero. -/
theorem NeffNodeRecord.exists_bit_iff {degree bound q : ℕ} {rec : GaussianScaledPolynomial}
    {P : ℚ[X]} (h : NeffNodeRecord degree bound rec P) (hq : bound < 2 ^ q) (j : ℕ) :
    (∃ b : Fin (2 ^ q), modularBit (((rec.numerator.coeff j).re : ℤ) : ZMod (2 ^ (2 ^ q))) b
      = true) ↔
      P.coeff j ≠ 0 := by
  rw [exists_modularBit_intCast_iff (Nat.two_pow_pos q) (h.real_fits hq j), ne_eq, ne_eq,
    h.coeff_eq_zero_iff]

end RelativizedClasses
