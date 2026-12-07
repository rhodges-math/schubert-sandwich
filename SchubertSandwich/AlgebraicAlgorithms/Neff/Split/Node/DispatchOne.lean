import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchCore

/-! # The record of the constant polynomial `1` -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The record of the constant polynomial `1` (numerator `1`, denominator `1`). -/
noncomputable def neffOneRecord : GaussianScaledPolynomial :=
  GaussianScaledPolynomial.constant (GaussianFraction.ofInt 1 0)

/-- The bits of the constant-one record: bit `0` of the real coefficient word `0` and bit `0` of
the denominator word. -/
def neffOneBit (q i : ℕ) : Bool := decide (i = 0 ∨ i = gaussianCoefficientCapacity q)

/-- The real numerator is one at degree zero and zero at every positive degree. -/
theorem neffOneRecord_coeff_re (j : ℕ) :
    (neffOneRecord.numerator.coeff j).re = if j = 0 then 1 else 0 := by
  simp only [neffOneRecord, GaussianScaledPolynomial.constant, GaussianFraction.ofInt,
    Polynomial.coeff_C]
  split_ifs <;> rfl

/-- The unit polynomial record has zero imaginary numerator coefficients. -/
theorem neffOneRecord_coeff_im (j : ℕ) : (neffOneRecord.numerator.coeff j).im = 0 := by
  simp only [neffOneRecord, GaussianScaledPolynomial.constant, GaussianFraction.ofInt,
    Polynomial.coeff_C]
  split_ifs <;> rfl

/-- The denominator of the unit polynomial record is one. -/
theorem neffOneRecord_denominator : neffOneRecord.denominator = 1 := rfl

private theorem modularBit_one' {W : ℕ} (hW : 0 < W) (b : Fin W) :
    modularBit ((1 : ℤ) : ZMod (2 ^ W)) b = decide (b.val = 0) := by
  unfold modularBit
  rw [Int.cast_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hW.ne')]
  exact Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_eq]; exact Nat.testBit_one_eq_true_iff_self_eq_zero)

private theorem modularBit_zero' {W : ℕ} (b : Fin W) : modularBit ((0 : ℤ) : ZMod (2 ^ W)) b
    = false := by
  unfold modularBit
  rw [Int.cast_zero, ZMod.val_zero, Nat.zero_testBit]

/-- The bit formula for the unit polynomial agrees with its record encoding. -/
theorem neffOneRecord_bits (q : ℕ) (i : Fin (scaledPolynomialRecordWidth q)) :
    scaledPolynomialRecordBits (q := q) neffOneRecord i = neffOneBit q i.val := by
  have h0 : 0 < 2 ^ q := Nat.two_pow_pos q
  have hi := i.isLt
  simp only [scaledPolynomialRecordWidth, gaussianCoefficientCapacity] at hi
  unfold scaledPolynomialRecordBits polynomialWithDenominatorBits gaussianPolynomialBits carryInputs
    polynomialPrefixBits neffOneBit
  simp only [gaussianCoefficientCapacity]
  by_cases h1 : i.val < 2 ^ q * 2 ^ q
  · have hc : i.val < 2 * (2 ^ q * 2 ^ q) := by omega
    simp only [hc, h1, ↓reduceDIte, PolynomialSystems.QuadraticComponents.coeff_componentPolynomial,
      PolynomialSystems.QuadraticComponents.component_false, Polynomial.coeff_map,
        gaussianWordReduction_re,
      neffOneRecord_coeff_re]
    by_cases hj : i.val / 2 ^ q = 0
    · have hlt : i.val < 2 ^ q := by
        rcases Nat.eq_zero_or_pos i.val with h | h
        · omega
        · exact (Nat.div_eq_zero_iff_lt h0).mp hj
      rw [ite_eq_left hj, modularBit_one' h0]
      simp only [Nat.mod_eq_of_lt hlt]
      congr 1
      apply propext
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · omega
    · rw [ite_eq_right hj, modularBit_zero']
      symm
      simp only [decide_eq_false_iff_not, not_or]
      constructor
      · intro h
        rw [h, Nat.zero_div] at hj
        exact hj rfl
      · omega
  · by_cases hc : i.val < 2 * (2 ^ q * 2 ^ q)
    · simp only [hc, h1, ↓reduceDIte,
      PolynomialSystems.QuadraticComponents.coeff_componentPolynomial,
        PolynomialSystems.QuadraticComponents.component_true, Polynomial.coeff_map,
          gaussianWordReduction_im,
        neffOneRecord_coeff_im, modularBit_zero']
      symm
      simp only [decide_eq_false_iff_not, not_or]
      omega
    · simp only [hc, ↓reduceDIte, neffOneRecord_denominator, Nat.cast_one]
      rw [← Int.cast_one (R := ZMod (2 ^ 2 ^ q)), modularBit_one' h0, Fin.val_mk]
      congr 1
      apply propext
      constructor
      · intro h
        exact Or.inr (by omega)
      · rintro (h | h) <;> omega

end RelativizedClasses
