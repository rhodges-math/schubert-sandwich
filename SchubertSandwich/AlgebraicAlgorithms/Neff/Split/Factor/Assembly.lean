import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Newton

/-! # Factors layer: the child record

`factorChild P k prec` has numerators `⌊2^prec · P.coeff j⌋` for `j ≤ k` (real, imaginary part
zero),
zero above `k`, and denominator `2^prec`; for a monic `P` of degree `k` the numerator at `k` is
`2^prec`. The assembly route writes exactly its record bits. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The child numerator. -/
noncomputable def factorChildNumerator (P : ℚ[X]) (k prec : ℕ) : GaussianNumerator[X] :=
  ∑ j ∈ Finset.range (k + 1), monomial j (⟨⌊(2 : ℚ) ^ prec * P.coeff j⌋, 0⟩ : GaussianNumerator)

/-- The child record. -/
noncomputable def factorChild (P : ℚ[X]) (k prec : ℕ) : GaussianScaledPolynomial :=
  ⟨factorChildNumerator P k prec, 2 ^ prec, by positivity⟩

/-- The child record uses the rounded integer numerator polynomial. -/
theorem factorChild_numerator (P : ℚ[X]) (k prec : ℕ) :
    (factorChild P k prec).numerator = factorChildNumerator P k prec := rfl

/-- The numerator coefficient is the scaled floor through the requested degree and zero above it. -/
theorem factorChildNumerator_coeff (P : ℚ[X]) (k prec j : ℕ) :
    (factorChildNumerator P k prec).coeff j =
      if j ≤ k then (⟨⌊(2 : ℚ) ^ prec * P.coeff j⌋, 0⟩ : GaussianNumerator) else 0 := by
  unfold factorChildNumerator
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (k + 1)) j]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The coefficient region holds the chosen real or imaginary modular word. -/
theorem scaledPolynomialRecordBits_coeff {q : ℕ} (p : GaussianScaledPolynomial) (imag : Bool)
    (jj bit : Fin (2 ^ q)) :
    scaledPolynomialRecordBits (q := q) p ⟨gaussianCoefficientAddress q imag jj.val bit.val, by
      have := gaussianCoefficientAddress_lt (q := q) imag jj bit; have := Nat.two_pow_pos q
      unfold scaledPolynomialRecordWidth; omega⟩ =
      modularBit (PolynomialSystems.QuadraticComponents.component imag ((p.numerator.map
        (gaussianWordReduction q)).coeff jj.val)) bit := by
  unfold scaledPolynomialRecordBits polynomialWithDenominatorBits
  rw [dite_eq_left (gaussianCoefficientAddress_lt (q := q) imag jj bit)]
  exact gaussianPolynomialBits_component _ imag jj bit

/-- The denominator region holds the positive denominator word. -/
theorem scaledPolynomialRecordBits_den {q : ℕ} (p : GaussianScaledPolynomial) (bit : Fin (2 ^ q)) :
    scaledPolynomialRecordBits (q := q) p ⟨gaussianCoefficientCapacity q + bit.val,
      Nat.add_lt_add_left bit.isLt _⟩ = modularBit (p.denominator : Word q) bit :=
  polynomialDenominatorBits_read _ _ bit

/-- Every modular bit of the zero word is false. -/
theorem modularBit_zero_word {q : ℕ} (bit : Fin (2 ^ q)) : modularBit (0 : Word q) bit = false := by
  unfold modularBit
  rw [ZMod.val_zero]
  exact Nat.zero_testBit _

/-- One output wire of the assembly. -/
theorem factorAssembly_eval {q k prec nW : ℕ} (P : ℚ[X]) (hP : P.coeff k = 1) (hk : k < 2 ^ q)
    (hprec : prec < 2 ^ q) (s : ℕ → Bool)
    (hs : ∀ j < k, ∀ bit : Fin (2 ^ q),
      s (j * nW + bit.val) = modularBit ((⌊(2 : ℚ) ^ prec * P.coeff j⌋ : ℤ) : Word q) bit)
    (w : Fin (scaledPolynomialRecordWidth q)) :
    (factorAssembly q k prec nW w.val).eval s = scaledPolynomialRecordBits (factorChild P k
      prec) w := by
  have hN : 0 < 2 ^ q := Nat.two_pow_pos q
  have hpow : 2 ^ prec < 2 ^ (2 ^ q) := Nat.pow_lt_pow_right (by decide) hprec
  have hw := w.isLt
  unfold scaledPolynomialRecordWidth gaussianCoefficientCapacity at hw
  unfold factorAssembly
  by_cases h1 : w.val < 2 ^ q * 2 ^ q
  · rw [ite_eq_left h1]
    simp only
    let jj : Fin (2 ^ q) := ⟨w.val / 2 ^ q, (Nat.div_lt_iff_lt_mul hN).mpr h1⟩
    let bit : Fin (2 ^ q) := ⟨w.val % 2 ^ q, Nat.mod_lt _ hN⟩
    have hR : scaledPolynomialRecordBits (factorChild P k prec) w =
        modularBit ((((factorChildNumerator P k prec).coeff jj.val).re : ℤ) : Word q) bit := by
      have hwE : w = ⟨gaussianCoefficientAddress q false jj.val bit.val, by
          have := gaussianCoefficientAddress_lt (q := q) false jj bit;
            unfold scaledPolynomialRecordWidth; omega⟩ := by
        apply Fin.ext
        simp only [gaussianCoefficientAddress, Bool.toNat_false, zero_mul, zero_add, jj, bit]
        exact (Nat.div_add_mod' w.val (2 ^ q)).symm
      rw [hwE, scaledPolynomialRecordBits_coeff, coeff_map,
        PolynomialSystems.QuadraticComponents.component_false,
        gaussianWordReduction_re]
      rfl
    rw [hR, factorChildNumerator_coeff]
    by_cases h2 : w.val / 2 ^ q < k
    · rw [ite_eq_left h2, ite_eq_left (show jj.val ≤ k by simp only [jj]; omega),
      AddressedGate.eval]
      exact hs _ h2 bit
    · rw [ite_eq_right h2]
      by_cases h3 : w.val / 2 ^ q = k
      · rw [ite_eq_left h3, ite_eq_left (show jj.val ≤ k by simp only [jj]; omega),
        AddressedGate.eval]
        have hjk : jj.val = k := h3
        show decide (w.val % 2 ^ q = prec) =
          modularBit ((⌊(2 : ℚ) ^ prec * P.coeff jj.val⌋ : ℤ) : Word q) bit
        rw [hjk, hP, mul_one, show ((2 : ℚ) ^ prec) = ((2 ^ prec : ℕ) : ℚ) by norm_num,
          Int.floor_natCast, Int.cast_natCast, modularBit_natCast_of_lt hpow, Nat.testBit_two_pow]
        simp only [bit]
        rw [decide_eq_decide]
        constructor <;> intro h <;> omega
      · rw [ite_eq_right h3, ite_eq_right (show ¬ jj.val ≤ k by simp only [jj]; omega),
        AddressedGate.eval,
          QuadraticAlgebra.re_zero, Int.cast_zero]
        exact (modularBit_zero_word bit).symm
  · rw [ite_eq_right h1]
    by_cases h2 : w.val < 2 * (2 ^ q * 2 ^ q)
    · rw [ite_eq_left h2, AddressedGate.eval]
      have h1' : w.val - 2 ^ q * 2 ^ q < 2 ^ q * 2 ^ q := by omega
      let jj : Fin (2 ^ q) := ⟨(w.val - 2 ^ q * 2 ^ q) / 2 ^ q, (Nat.div_lt_iff_lt_mul hN).mpr h1'⟩
      let bit : Fin (2 ^ q) := ⟨(w.val - 2 ^ q * 2 ^ q) % 2 ^ q, Nat.mod_lt _ hN⟩
      have hwE : w = ⟨gaussianCoefficientAddress q true jj.val bit.val, by
          have := gaussianCoefficientAddress_lt (q := q) true jj bit;
            unfold scaledPolynomialRecordWidth; omega⟩ := by
        apply Fin.ext
        simp only [gaussianCoefficientAddress, Bool.toNat_true, one_mul, jj, bit]
        have := Nat.div_add_mod' (w.val - 2 ^ q * 2 ^ q) (2 ^ q)
        omega
      rw [hwE, scaledPolynomialRecordBits_coeff, coeff_map,
        PolynomialSystems.QuadraticComponents.component_true,
        gaussianWordReduction_im, factorChild_numerator, factorChildNumerator_coeff]
      split_ifs
      · exact (modularBit_zero_word bit).symm.trans (by rw [Int.cast_zero])
      · rw [QuadraticAlgebra.im_zero, Int.cast_zero]
        exact (modularBit_zero_word bit).symm
    · rw [ite_eq_right h2, AddressedGate.eval]
      let bit : Fin (2 ^ q) := ⟨w.val - gaussianCoefficientCapacity q, by
        unfold gaussianCoefficientCapacity; omega⟩
      have hwE : w = ⟨gaussianCoefficientCapacity q + bit.val, Nat.add_lt_add_left bit.isLt _⟩ := by
        apply Fin.ext
        simp only [bit, gaussianCoefficientCapacity]
        omega
      rw [hwE, scaledPolynomialRecordBits_den]
      show _ = modularBit (((2 ^ prec : ℕ) : ZMod (2 ^ (2 ^ q)))) bit
      rw [modularBit_natCast_of_lt hpow, Nat.testBit_two_pow]
      simp only [bit, gaussianCoefficientCapacity]
      rw [decide_eq_decide]
      constructor <;> intro h <;> omega

end RelativizedClasses
